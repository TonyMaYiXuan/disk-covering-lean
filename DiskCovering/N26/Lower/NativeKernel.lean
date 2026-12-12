module

@[expose] public section

/-! Pure `Init`-only compiled computational kernels for N26:
1. B16 ring difference-closure metric (`B16.Ring.Metric`: `initial`, `closed`, `consistent`).
2. B16 uniform 10-face triangulation census bitmask search (`B16.Uniform.Census`).
3. Exact integer Hermitian Schur checker (`B16.K9.Signed.Model` and friends).
-/

namespace DiskCovering.N26.Lower.NativeKernel

/-! ## Part 1: B16 Ring Metric (26-vertex Bitmask BFS + 16×16 Floyd-Warshall) -/

def metricD0 : Nat := 100000000000
def metricD0Int : Int := 100000000000

def metricFee : Nat → Nat
  | 0 => 7541080462
  | 1 => 15552982277
  | 2 => 24864945686
  | _ => 38806144099

def endMask (i : Nat) : UInt32 :=
  ((1 : UInt32) <<< i.toUInt32) ||| ((1 : UInt32) <<< ((i + 1) % 16).toUInt32)

def endMasks16 : Array UInt32 :=
  Array.ofFn (n := 16) fun i => endMask i.val

def ballStep (groups : Array UInt32) (last : UInt32) : UInt32 :=
  groups.foldl (fun acc g => if (last &&& g) != 0 then acc ||| g else acc) last

def ballsForAnchor (groups : Array UInt32) (i : Nat) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let b0 := endMask i
  let b1 := ballStep groups b0
  let b2 := ballStep groups b1
  let b3 := ballStep groups b2
  (b0, b1, b2, b3)

def cutFromBalls (b : UInt32 × UInt32 × UInt32 × UInt32) (i j : Nat) : Nat :=
  let k := (j + 16 - i) % 16
  let raw := min metricD0 (k * metricFee 0)
  if k ≤ 8 then
    let ej := endMask j
    let a0 := if (b.1 &&& ej) != 0 then min raw (metricFee 0) else raw
    let a1 := if (b.2.1 &&& ej) != 0 then min a0 (metricFee 1) else a0
    let a2 := if (b.2.2.1 &&& ej) != 0 then min a1 (metricFee 2) else a1
    if (b.2.2.2 &&& ej) != 0 then min a2 (metricFee 3) else a2
  else raw

def metricInitial (faceMasks : Array UInt32) : Array (Array Int) :=
  let groups := faceMasks ++ endMasks16
  let allBalls := Array.ofFn (n := 16) fun i => ballsForAnchor groups i.val
  Array.ofFn (n := 16) fun i =>
    let bi := allBalls[i.val]!
    Array.ofFn (n := 16) fun j =>
      Int.ofNat (cutFromBalls bi i.val j.val) - (if j.val < i.val then metricD0Int else 0)

def matGet16 (fallback : Int) (M : Array (Array Int)) (i j : Nat) : Int :=
  (M.getD i #[]).getD j fallback

def relax16 (fallback : Int) (M : Array (Array Int)) (k : Nat) : Array (Array Int) :=
  let rowK := M.getD k #[]
  Array.ofFn (n := 16) fun i =>
    let rowI := M.getD i.val #[]
    let mik := rowI.getD k fallback
    Array.ofFn (n := 16) fun j =>
      min (rowI.getD j.val fallback) (mik + rowK.getD j.val fallback)

def closeFrom16Aux (fallback : Int) : Nat → Array (Array Int) → Array (Array Int)
  | 0, M => M
  | r + 1, M =>
      let k := 16 - (r + 1)
      closeFrom16Aux fallback r (relax16 fallback M k)

def metricCloseFrom16 (fallback : Int) (M : Array (Array Int)) : Array (Array Int) :=
  closeFrom16Aux fallback 16 M

def metricClosed (faceMasks : Array UInt32) : Array (Array Int) :=
  metricCloseFrom16 metricD0Int (metricInitial faceMasks)

def checkDiag16Aux (M : Array (Array Int)) : Nat → Bool
  | 0 => true
  | r + 1 =>
      let i := 16 - (r + 1)
      decide (0 ≤ matGet16 metricD0Int M i i) && checkDiag16Aux M r

def metricConsistent (faceMasks : Array UInt32) : Bool :=
  checkDiag16Aux (metricClosed faceMasks) 16

/-! ## Part 2: B16 Uniform 10-Face Census Bitmask Search -/

def censusHasBit (lo hi : UInt64) (f : Nat) : Bool :=
  if f < 64 then
    ((lo >>> f.toUInt64) &&& 1) == 1
  else
    ((hi >>> (f - 64).toUInt64) &&& 1) == 1

def censusSetBit (lo hi : UInt64) (f : Nat) : UInt64 × UInt64 :=
  if f < 64 then
    (lo ||| ((1 : UInt64) <<< f.toUInt64), hi)
  else
    (lo, hi ||| ((1 : UInt64) <<< (f - 64).toUInt64))

def censusIncEdges (cnt : Array Nat) : List Nat → Array Nat
  | [] => cnt
  | e :: es => censusIncEdges (cnt.set! e (cnt.getD e 0 + 1)) es

def censusFits (rimArr : Array Bool) (edgesArr : Array (List Nat))
    (lo hi : UInt64) (cnt : Array Nat) (f : Nat) : Bool :=
  !(censusHasBit lo hi f) &&
    (edgesArr.getD f []).all fun e =>
      cnt.getD e 0 < (if rimArr.getD e false then 1 else 2)

def censusNeed (rimArr : Array Bool) (cnt : Array Nat) (e : Nat) : Bool :=
  if rimArr.getD e false then cnt.getD e 0 == 0 else cnt.getD e 0 == 1

def censusNeedEdgesAux (rimArr : Array Bool) (cnt : Array Nat) : Nat → List Nat
  | 0 => []
  | r + 1 =>
      let e := 45 - (r + 1)
      if censusNeed rimArr cnt e then e :: censusNeedEdgesAux rimArr cnt r
      else censusNeedEdgesAux rimArr cnt r

def censusSmaller (a b : List Nat) : List Nat :=
  if b.length < a.length then b else a

def censusAllFacesFitAux (rimArr : Array Bool) (edgesArr : Array (List Nat))
    (lo hi : UInt64) (cnt : Array Nat) : Nat → List Nat
  | 0 => []
  | r + 1 =>
      let f := 120 - (r + 1)
      if censusFits rimArr edgesArr lo hi cnt f then
        f :: censusAllFacesFitAux rimArr edgesArr lo hi cnt r
      else
        censusAllFacesFitAux rimArr edgesArr lo hi cnt r

def censusChoices (rimArr : Array Bool) (edgesArr facesArr : Array (List Nat))
    (lo hi : UInt64) (cnt : Array Nat) : List Nat → List Nat
  | [] => censusAllFacesFitAux rimArr edgesArr lo hi cnt 120
  | e :: es =>
      let opts (v : Nat) : List Nat :=
        (facesArr.getD v []).filter (censusFits rimArr edgesArr lo hi cnt)
      (es.map opts).foldl censusSmaller (opts e)

def censusCheckIncidenceAux (rimArr : Array Bool) (cnt : Array Nat) : Nat → Bool
  | 0 => true
  | r + 1 =>
      let e := 45 - (r + 1)
      let c := cnt.getD e 0
      (if rimArr.getD e false then c == 1 else c == 0 || c == 2) &&
        censusCheckIncidenceAux rimArr cnt r

def censusCheckTrianglesAux (edgesArr : Array (List Nat))
    (lo hi : UInt64) (cnt : Array Nat) : Nat → Bool
  | 0 => true
  | r + 1 =>
      let f := 120 - (r + 1)
      (!((edgesArr.getD f []).all fun e => decide (0 < cnt.getD e 0)) || censusHasBit lo hi f) &&
        censusCheckTrianglesAux edgesArr lo hi cnt r

def censusDegreeAux (pairHas : Array Bool) (cnt : Array Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | r + 1, acc =>
      let e := 45 - (r + 1)
      censusDegreeAux pairHas cnt r
        (if pairHas.getD e false && decide (0 < cnt.getD e 0) then acc + 1 else acc)

def censusClosed (rimArr pairHas8 pairHas9 : Array Bool) (edgesArr : Array (List Nat))
    (lo hi : UInt64) (cnt : Array Nat) : Bool :=
  censusCheckIncidenceAux rimArr cnt 45 &&
    censusCheckTrianglesAux edgesArr lo hi cnt 120 &&
    decide (4 ≤ censusDegreeAux pairHas8 cnt 45 0 && 4 ≤ censusDegreeAux pairHas9 cnt 45 0)

def censusEncodeActionAux (maskRow : Array Nat) (lo hi : UInt64) : Nat → Nat → Nat
  | 0, acc => acc
  | r + 1, acc =>
      let f := 120 - (r + 1)
      censusEncodeActionAux maskRow lo hi r
        (if censusHasBit lo hi f then acc ||| maskRow.getD f 0 else acc)

def censusListedAux (maskArr : Array (Array Nat)) (coreOpts : Array Nat)
    (lo hi : UInt64) : Nat → Bool
  | 0 => false
  | r + 1 =>
      let g := maskArr.size - (r + 1)
      let code := censusEncodeActionAux (maskArr.getD g #[]) lo hi 120 0
      coreOpts.any (· == code) || censusListedAux maskArr coreOpts lo hi r

def censusTestAux (rimArr pairHas8 pairHas9 : Array Bool)
    (edgesArr facesArr : Array (List Nat))
    (maskArr : Array (Array Nat)) (coreOpts : Array Nat) :
    Nat → UInt64 → UInt64 → Array Nat → Bool
  | 0, lo, hi, cnt =>
      !(censusClosed rimArr pairHas8 pairHas9 edgesArr lo hi cnt) ||
        censusListedAux maskArr coreOpts lo hi maskArr.size
  | fuel + 1, lo, hi, cnt =>
      let needEdges := censusNeedEdgesAux rimArr cnt 45
      if 3 * (fuel + 1) < needEdges.length then true
      else
        (censusChoices rimArr edgesArr facesArr lo hi cnt needEdges).all fun f =>
          let (lo', hi') := censusSetBit lo hi f
          let cnt' := censusIncEdges cnt (edgesArr.getD f [])
          censusTestAux rimArr pairHas8 pairHas9 edgesArr facesArr maskArr coreOpts fuel lo' hi' cnt'

def censusTest (rimArr pairHas8 pairHas9 : Array Bool)
    (edgesArr facesArr : Array (List Nat))
    (maskArr : Array (Array Nat)) (coreOpts : Array Nat) : Bool :=
  censusTestAux rimArr pairHas8 pairHas9 edgesArr facesArr maskArr coreOpts
    10 0 0 (Array.replicate 45 0)

/-! ## Part 3: Exact Integer Hermitian Schur Kernel (77×77 & arbitrary `n`) -/

def hView (t : Array (Array Int)) (i j : Nat) : Int :=
  (t.getD i #[]).getD j 0

def hZero (n : Nat) : Array (Array Int) :=
  Array.replicate n (Array.replicate n 0)

def hAdd (t : Array (Array Int)) (a b : Nat) (v : Int) : Array (Array Int) :=
  if ha : a < t.size then
    let row := t[a]
    if hb : b < row.size then
      t.set a (row.set b (row[b] + v))
    else t
  else t

/-- Encoded atom: tag 0 = norm a, tag 1 = rod a b, tag 2 = cross a b. -/
def commonDen : List (Rat × Nat × Nat × Nat) → Nat
  | [] => 1
  | (q, _) :: rest => Nat.lcm q.den (commonDen rest)

def addAtom (M : Nat) (st : Array (Array Int) × Array (Array Int))
    (item : Rat × Nat × Nat × Nat) : Array (Array Int) × Array (Array Int) :=
  let (q, tag, a, b) := item
  let h : Int := q.num * Int.ofNat (M / q.den)
  match tag with
  | 0 => (hAdd st.1 a a (2 * h), st.2)
  | 1 =>
      let A1 := hAdd st.1 a a (2 * h)
      let A2 := hAdd A1 b b (2 * h)
      let A3 := hAdd A2 a b (-(2 * h))
      let A4 := hAdd A3 b a (-(2 * h))
      (A4, st.2)
  | _ =>
      let B1 := hAdd st.2 a b h
      let B2 := hAdd B1 b a (-h)
      (st.1, B2)

def buildTablesAux (M : Nat) : List (Rat × Nat × Nat × Nat) →
    Array (Array Int) × Array (Array Int) → Array (Array Int) × Array (Array Int)
  | [], st => st
  | item :: rest, st => buildTablesAux M rest (addAtom M st item)

def hActive (A B : Array (Array Int)) (k j : Nat) : Bool :=
  decide (k < j) && (hView A k j != 0 || hView B k j != 0)

def hActiveCountAux (n : Nat) (A B : Array (Array Int)) (k : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | r + 1, acc =>
      let j := n - (r + 1)
      hActiveCountAux n A B k r (if hActive A B k j then acc + 1 else acc)

def checkZeroRowAux (n : Nat) (A B : Array (Array Int)) (k : Nat) : Nat → Bool
  | 0 => true
  | r + 1 =>
      let j := n - (r + 1)
      (if k < j then hView A k j == 0 && hView B k j == 0 else true) &&
        checkZeroRowAux n A B k r

def elimStep (n k : Nat) (A B : Array (Array Int)) (p : Int) (cnt : Nat) :
    Array (Array Int) × Array (Array Int) :=
  let rowAk := A.getD k #[]
  let rowBk := B.getD k #[]
  let act := Array.ofFn (n := n) fun j =>
    decide (k < j.val) && (rowAk.getD j.val 0 != 0 || rowBk.getD j.val 0 != 0)
  let zeroRow := Array.replicate n (0 : Int)
  let A' := Array.ofFn (n := n) fun i =>
    if i.val ≤ k then zeroRow
    else
      let rowAi := A.getD i.val #[]
      if act[i.val]! then
        let aki := rowAk.getD i.val 0
        let bki := rowBk.getD i.val 0
        Array.ofFn (n := n) fun j =>
          if j.val ≤ k then 0
          else if i.val == j.val then
            rowAi.getD i.val 0 - Int.ediv (aki * aki + bki * bki + p - 1) p - 2 * Int.ofNat (cnt - 1)
          else if act[j.val]! then
            let akj := rowAk.getD j.val 0
            let bkj := rowBk.getD j.val 0
            if i.val < j.val then
              rowAi.getD j.val 0 - Int.ediv (aki * akj + bki * bkj) p
            else
              hView A j.val i.val - Int.ediv (akj * aki + bkj * bki) p
          else rowAi.getD j.val 0
      else
        Array.ofFn (n := n) fun j =>
          if j.val ≤ k then 0 else rowAi.getD j.val 0
  let B' := Array.ofFn (n := n) fun i =>
    if i.val ≤ k then zeroRow
    else
      let rowBi := B.getD i.val #[]
      if act[i.val]! then
        let aki := rowAk.getD i.val 0
        let bki := rowBk.getD i.val 0
        Array.ofFn (n := n) fun j =>
          if j.val ≤ k then 0
          else if i.val == j.val then 0
          else if act[j.val]! then
            let akj := rowAk.getD j.val 0
            let bkj := rowBk.getD j.val 0
            if i.val < j.val then
              rowBi.getD j.val 0 - Int.ediv (aki * bkj - bki * akj) p
            else
              -(hView B j.val i.val - Int.ediv (akj * bki - bkj * aki) p)
          else rowBi.getD j.val 0
      else
        Array.ofFn (n := n) fun j =>
          if j.val ≤ k then 0
          else if i.val == j.val then 0
          else rowBi.getD j.val 0
  (A', B')

def runSchur (n : Nat) (k : Nat) (st : Array (Array Int) × Array (Array Int)) : Bool :=
  if k < n then
    let A := st.1
    let B := st.2
    let p := hView A k k
    if p == 0 then
      if checkZeroRowAux n A B k n then runSchur n (k + 1) st else false
    else if 0 < p then
      let cnt := hActiveCountAux n A B k n 0
      runSchur n (k + 1) (elimStep n k A B p cnt)
    else false
  else true
termination_by n - k

def hermitianSchurCheck (n : Nat) (ts : List (Rat × Nat × Nat × Nat)) : Bool :=
  let M := commonDen ts * (2 ^ 32)
  let st := buildTablesAux M ts (hZero n, hZero n)
  runSchur n 0 st

/-! ## Part 1b: B16 Ring Metric on Pre-Built Group Masks (`CapWords.MetricBits`) -/

def mask26 : UInt32 := 67108863

def metricInitialGroups (gs : Array UInt32) : Array (Array Int) :=
  let groups := gs.map (· &&& mask26)
  let allBalls := Array.ofFn (n := 16) fun i => ballsForAnchor groups i.val
  Array.ofFn (n := 16) fun i =>
    let bi := allBalls[i.val]!
    Array.ofFn (n := 16) fun j =>
      Int.ofNat (cutFromBalls bi i.val j.val) - (if j.val < i.val then metricD0Int else 0)

def metricConsistentGroups (gs : Array UInt32) : Bool :=
  checkDiag16Aux (metricCloseFrom16 metricD0Int (metricInitialGroups gs)) 16

/-! ## Part 4: B16 Face-Bitmask, Adjacency & Fan-Layout Kernels (`CapsDispatch` & friends) -/

def faceMask3 (a b c : Nat) : UInt32 :=
  ((1 : UInt32) <<< (a % 26).toUInt32) |||
  ((1 : UInt32) <<< (b % 26).toUInt32) |||
  ((1 : UInt32) <<< (c % 26).toUInt32)

def arrayContainsU32Aux (arr : Array UInt32) (x : UInt32) : Nat → Bool
  | 0 => false
  | r + 1 =>
      let i := arr.size - (r + 1)
      (arr.getD i 0 == x) || arrayContainsU32Aux arr x r

def arrayContainsU32 (arr : Array UInt32) (x : UInt32) : Bool :=
  arrayContainsU32Aux arr x arr.size

def arrayAllContainedAux (need haveArr : Array UInt32) : Nat → Bool
  | 0 => true
  | r + 1 =>
      let i := need.size - (r + 1)
      arrayContainsU32 haveArr (need.getD i 0) && arrayAllContainedAux need haveArr r

def arrayAllContained (need haveArr : Array UInt32) : Bool :=
  arrayAllContainedAux need haveArr need.size

def arrayContainsU32From (arr : Array UInt32) (x : UInt32) (start : Nat) : Nat → Bool
  | 0 => false
  | r + 1 =>
      let i := arr.size - (r + 1)
      (if start ≤ i then arr.getD i 0 == x else false) || arrayContainsU32From arr x start r

def arrayNodupU32Aux (arr : Array UInt32) : Nat → Bool
  | 0 => true
  | r + 1 =>
      let i := arr.size - (r + 1)
      !arrayContainsU32From arr (arr.getD i 0) (i + 1) r && arrayNodupU32Aux arr r

def arrayNodupU32 (arr : Array UInt32) : Bool :=
  arrayNodupU32Aux arr arr.size

def buildAdj26 (groups : Array UInt32) : Array UInt32 :=
  Array.ofFn (n := 26) fun v =>
    let bv : UInt32 := (1 : UInt32) <<< v.val.toUInt32
    groups.foldl (fun acc g => if (g &&& bv) != 0 then acc ||| g else acc) 0

def closeBit (adj : Array UInt32) (a b : Nat) (far : Bool) : Bool :=
  let ma := adj.getD a 0
  ((ma &&& ((1 : UInt32) <<< b.toUInt32)) != 0) ||
    (far && ((ma &&& adj.getD b 0) != 0))

def checkEdgesCloseAux (adj : Array UInt32) (edges : Array (Nat × Nat × Bool)) : Nat → Bool
  | 0 => true
  | r + 1 =>
      let i := edges.size - (r + 1)
      let e := edges.getD i (0, 0, false)
      closeBit adj e.1 e.2.1 e.2.2 && checkEdgesCloseAux adj edges r

def checkEdgesClose (adj : Array UInt32) (edges : Array (Nat × Nat × Bool)) : Bool :=
  checkEdgesCloseAux adj edges edges.size

def filterCoreMasksAux (coreMasks : Array UInt32) (c : Nat) : Nat → Array UInt32 → Array UInt32
  | 0, acc => acc
  | r + 1, acc =>
      let i := 120 - (r + 1)
      filterCoreMasksAux coreMasks c r
        (if c.testBit i then acc.push (coreMasks.getD i 0) else acc)

def filterCoreMasks (coreMasks : Array UInt32) (c : Nat) : Array UInt32 :=
  filterCoreMasksAux coreMasks c 120 #[]

def equiv3 (a₁ b₁ c₁ a₂ b₂ c₂ : Nat) : Bool :=
  (a₁ == a₂ && b₁ == b₂ && c₁ == c₂) ||
  (b₁ == a₂ && c₁ == b₂ && a₁ == c₂) ||
  (c₁ == a₂ && a₁ == b₂ && b₁ == c₂)

def covered3Aux (rows : Array (Nat × Nat × Nat)) (q : Nat × Nat × Nat) : Nat → Bool
  | 0 => false
  | r + 1 =>
      let i := rows.size - (r + 1)
      let u := rows.getD i (0, 0, 0)
      equiv3 q.1 q.2.1 q.2.2 u.1 u.2.1 u.2.2 || covered3Aux rows q r

def allCovered3Aux (rows fs : Array (Nat × Nat × Nat)) : Nat → Bool
  | 0 => true
  | r + 1 =>
      let i := fs.size - (r + 1)
      covered3Aux rows (fs.getD i (0, 0, 0)) rows.size && allCovered3Aux rows fs r

def fanLayoutMatches (fs rows : Array (Nat × Nat × Nat)) : Bool :=
  arrayNodupU32 (fs.map fun t => faceMask3 t.1 t.2.1 t.2.2) &&
    allCovered3Aux rows fs fs.size

def arrayContainsNatAux (arr : Array Nat) (x : Nat) : Nat → Bool
  | 0 => false
  | r + 1 =>
      let i := arr.size - (r + 1)
      (arr.getD i 0 == x) || arrayContainsNatAux arr x r

def arrayContainsNat (arr : Array Nat) (x : Nat) : Bool :=
  arrayContainsNatAux arr x arr.size

def ringFaceMasksGo (k : Nat) : Nat → Nat → List Nat → Array UInt32 → Array UInt32
  | _, _, [], acc => acc
  | i, pref, d :: rest, acc =>
      let m := faceMask3 (pref % 16) (16 + (i + k - 1) % k) (16 + i)
      ringFaceMasksGo k (i + 1) (pref + d) rest (acc.push m)

def ringFaceMasks (w : List Nat) : Array UInt32 :=
  ringFaceMasksGo w.length 0 0 w #[]

def sectorFaceMasksGo (i : Nat) : Nat → List Nat → Array UInt32 → Array UInt32
  | _, [], acc => acc
  | x, w :: rest, acc =>
      let acc₁ := acc.push (faceMask3 (x % 16) ((x + w) % 16) (16 + i))
      let acc₂ := if w == 2 then acc₁.push (faceMask3 (x % 16) ((x + 1) % 16) ((x + 2) % 16)) else acc₁
      sectorFaceMasksGo i (x + w) rest acc₂

def outerFaceMasksGo : Nat → Nat → List (List Nat) → Array UInt32 → Array UInt32
  | _, _, [], acc => acc
  | i, off, ds :: rest, acc =>
      let acc' := sectorFaceMasksGo i off ds acc
      outerFaceMasksGo (i + 1) (off + ds.sum) rest acc'

def outerFaceMasks (rs : List (List Nat)) : Array UInt32 :=
  outerFaceMasksGo 0 0 rs #[]

def networkMasks (coreMasks : Array UInt32) (rs : List (List Nat)) (c : Nat) : Array UInt32 :=
  ringFaceMasks (rs.map List.sum) ++ filterCoreMasks coreMasks c ++ outerFaceMasks rs

def positiveSectorRowsGo (i : Nat) : Nat → List Nat → Array (Nat × Nat × Nat) → Array (Nat × Nat × Nat)
  | _, [], acc => acc
  | x, w :: rest, acc =>
      let acc₁ := acc.push (x % 16, (x + w) % 16, 16 + i)
      let acc₂ := if w == 2 then acc₁.push (x % 16, (x + 1) % 16, (x + 2) % 16) else acc₁
      positiveSectorRowsGo i (x + w) rest acc₂

def positiveRowsGo (k : Nat) : Nat → Nat → List (List Nat) → Array (Nat × Nat × Nat) → Array (Nat × Nat × Nat)
  | _, _, [], acc => acc
  | i, off, ds :: rest, acc =>
      let left := (i + k - 1) % k
      let acc₁ := acc.push (off % 16, 16 + i, 16 + left)
      let acc₂ := positiveSectorRowsGo i off ds acc₁
      positiveRowsGo k (i + 1) (off + ds.sum) rest acc₂

def positiveRowsArr (rs : List (List Nat)) : Array (Nat × Nat × Nat) :=
  positiveRowsGo rs.length 0 0 rs #[]

def rootRows9Aux (rootIdx9 : Array Nat) (c : Nat) : Nat → Array (Nat × Nat × Nat) → Array (Nat × Nat × Nat)
  | 0, acc => acc
  | r + 1, acc =>
      let i := 9 - (r + 1)
      let j := (i + 1) % 9
      let idx := rootIdx9.getD i 120
      rootRows9Aux rootIdx9 c r (if c.testBit idx then acc.push (16 + i, 16 + j, 25) else acc)

def fanRowsArr (rootIdx9 : Array Nat) (rs : List (List Nat)) (c : Nat) : Array (Nat × Nat × Nat) :=
  let pos := positiveRowsArr rs
  if rs.length == 9 then rootRows9Aux rootIdx9 c 9 pos else pos

/-! ## Part 5: Candidate Hessian Sparse Accumulation & Exact 15×15 Rational LDL -/

def hessianScaleFor (tables : Array (Int × Int)) (width pos neg : Nat) (cos sin err : Int)
    (k : List Nat) : Int :=
  let n := k.foldl (fun count i => count +
    (if pos.testBit i then 5 else 0) + (if neg.testBit i then 1 else 0)) 0
  let cs := tables.getD (25 * width + n) (0, 0)
  cos * cs.1 + sin * cs.2 - err * 10000000

def hessianAccumOuterInner (acc : Array Int) (s ci : Int) (rowOff : Nat)
    (freq : Array (Nat × Int)) : Nat → Array Int
  | 0 => acc
  | r + 1 =>
      let idxF := freq.size - (r + 1)
      let p := freq.getD idxF (0, 0)
      let idx := rowOff + (p.1 - 1)
      let acc' :=
        if h : idx < acc.size then
          acc.set idx (acc[idx] + s * ci * p.2)
        else acc
      hessianAccumOuterInner acc' s ci rowOff freq r

def hessianAccumOuterOuter (acc : Array Int) (s : Int) (freq : Array (Nat × Int)) : Nat → Array Int
  | 0 => acc
  | r + 1 =>
      let idxF := freq.size - (r + 1)
      let p := freq.getD idxF (0, 0)
      let acc' := hessianAccumOuterInner acc s p.2 ((p.1 - 1) * 15) freq freq.size
      hessianAccumOuterOuter acc' s freq r

def hessianPlainMatrixAux (tables : Array (Int × Int))
    (modes : Array (Nat × Nat × Nat × Int × Int × Int × Array (Nat × Int)))
    (k : List Nat) : Nat → Array Int → Array Int
  | 0, acc => acc
  | r + 1, acc =>
      let idx := modes.size - (r + 1)
      let m := modes.getD idx (0, 0, 0, 0, 0, 0, #[])
      let s := hessianScaleFor tables m.1 m.2.1 m.2.2.1 m.2.2.2.1 m.2.2.2.2.1 m.2.2.2.2.2.1 k
      let acc' := hessianAccumOuterOuter acc s m.2.2.2.2.2.2 m.2.2.2.2.2.2.size
      hessianPlainMatrixAux tables modes k r acc'

def hessianPlainMatrix (safety : Int) (tables : Array (Int × Int))
    (modes : Array (Nat × Nat × Nat × Int × Int × Int × Array (Nat × Int)))
    (k : List Nat) : Array Int :=
  let init := Array.ofFn (n := 225) fun i => if i.val % 16 == 0 then -safety else 0
  hessianPlainMatrixAux tables modes k modes.size init

def ldlSumPivotAux (L : Array (Array Rat)) (D : Array Rat) (k : Nat) : Nat → Rat → Rat
  | 0, acc => acc
  | r + 1, acc =>
      let j := k - (r + 1)
      let lkj := (L.getD k #[]).getD j 0
      ldlSumPivotAux L D k r (acc + lkj * lkj * D.getD j 0)

def ldlSumOffAux (L : Array (Array Rat)) (D : Array Rat) (i k : Nat) : Nat → Rat → Rat
  | 0, acc => acc
  | r + 1, acc =>
      let j := k - (r + 1)
      let lij := (L.getD i #[]).getD j 0
      let lkj := (L.getD k #[]).getD j 0
      ldlSumOffAux L D i k r (acc + lij * lkj * D.getD j 0)

def ldlStep15 (A : Array Rat) (st : Array (Array Rat) × Array Rat) (k : Nat) :
    Array (Array Rat) × Array Rat :=
  let L := st.1
  let D := st.2
  let pivot := A.getD (15 * k + k) 0 - ldlSumPivotAux L D k k 0
  let L' := Array.ofFn (n := 15) fun i =>
    let rowI := L.getD i.val #[]
    Array.ofFn (n := 15) fun j =>
      if j.val == k then
        if i.val == k then 1
        else if k < i.val then
          (A.getD (15 * i.val + k) 0 - ldlSumOffAux L D i.val k k 0) / pivot
        else 0
      else rowI.getD j.val 0
  let D' := Array.ofFn (n := 15) fun i =>
    if i.val == k then pivot else D.getD i.val 0
  (L', D')

def ldlRun15Aux (A : Array Rat) : Nat → Array (Array Rat) × Array Rat → Array (Array Rat) × Array Rat
  | 0, st => st
  | r + 1, st =>
      let k := 15 - (r + 1)
      ldlRun15Aux A r (ldlStep15 A st k)

def ldlFactorSumAux (L : Array (Array Rat)) (D : Array Rat) (i j : Nat) : Nat → Rat → Rat
  | 0, acc => acc
  | r + 1, acc =>
      let k := 15 - (r + 1)
      let lik := (L.getD i #[]).getD k 0
      let term :=
        if lik == 0 then 0
        else
          let ljk := (L.getD j #[]).getD k 0
          if ljk == 0 then 0 else lik * D.getD k 0 * ljk
      ldlFactorSumAux L D i j r (acc + term)

def ldlCheckUnitLowerRowAux (L : Array (Array Rat)) (i : Nat) : Nat → Bool
  | 0 => true
  | r + 1 =>
      let j := 15 - (r + 1)
      let ok :=
        if i == j then (L.getD i #[]).getD j 0 == 1
        else if i < j then (L.getD i #[]).getD j 0 == 0
        else true
      ok && ldlCheckUnitLowerRowAux L i r

def ldlCheckUnitLowerAux (L : Array (Array Rat)) : Nat → Bool
  | 0 => true
  | r + 1 =>
      let i := 15 - (r + 1)
      ldlCheckUnitLowerRowAux L i 15 && ldlCheckUnitLowerAux L r

def ldlCheckFactorRowAux (A : Array Rat) (L : Array (Array Rat)) (D : Array Rat) (i : Nat) : Nat → Bool
  | 0 => true
  | r + 1 =>
      let j := 15 - (r + 1)
      (A.getD (15 * i + j) 0 == ldlFactorSumAux L D i j 15 0) &&
        ldlCheckFactorRowAux A L D i r

def ldlCheckFactorAux (A : Array Rat) (L : Array (Array Rat)) (D : Array Rat) : Nat → Bool
  | 0 => true
  | r + 1 =>
      let i := 15 - (r + 1)
      ldlCheckFactorRowAux A L D i 15 && ldlCheckFactorAux A L D r

def ldlCheckPivotsAux (D : Array Rat) : Nat → Bool
  | 0 => true
  | r + 1 =>
      let i := 15 - (r + 1)
      decide ((0 : Rat) < D.getD i 0) && ldlCheckPivotsAux D r

def ldlCheck15 (a : Array Int) : Bool :=
  let A : Array Rat := Array.ofFn (n := 225) fun idx => Rat.ofInt (a.getD idx.val 0)
  let initL : Array (Array Rat) :=
    Array.ofFn (n := 15) fun i => Array.ofFn (n := 15) fun j => if i.val == j.val then 1 else 0
  let initD : Array Rat := Array.replicate 15 0
  let st := ldlRun15Aux A 15 (initL, initD)
  ldlCheckUnitLowerAux st.1 15 && ldlCheckFactorAux A st.1 st.2 15 && ldlCheckPivotsAux st.2 15

end DiskCovering.N26.Lower.NativeKernel

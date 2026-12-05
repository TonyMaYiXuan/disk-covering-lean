module

@[expose] public section

/-!
Pure `Init`-only computational kernels for `N20`, compiled as native code
(`precompileModules = true`) to accelerate finite normal-form coverage checks
and the 102x102 rational interval congruence positivity check.

All soundness proofs live in the consuming modules (`FiniteCoverageCheck`,
`IntervalPositive`, and `Actual`).
-/

namespace DiskCovering.N20.Classification.NativeKernel

/-! ### Part 1: Origin-lens, angular windows, bitmask irredundancy, and transport matching -/

abbrev RawMatrix := Array (Array Int)

def D : Int := 10000000
def A : Int := 873043
def C4 : Int := 1822179
def C6 : Int := 3019184
def AO : Int := 691707
def CO : Int := 2238931

def intercepts : Array Int :=
  #[230660, 253782, 301936, 348725, 435895, 537867, 662819, 935446, 1288151, 3417387]

def slopes : Array Int :=
  #[244615, 899387, 1957983, 2846131, 4355268, 6009504, 7959017, 12079926, 17299391, 48282718]

def prices : List (Int × Int) :=
  (CO, 0) :: (List.range 10).map
    (fun i => (10 * intercepts.getD i 0, 10 * slopes.getD i 0))

def matrixGet (M : RawMatrix) (i j : Nat) : Int :=
  (M.getD i #[]).getD j 0

def closedEdge (B : Nat) (M : RawMatrix) (i j : Nat) (w : Int) : Option RawMatrix :=
  if matrixGet M i j ≤ w then some M
  else if w + matrixGet M j i < 0 then none
  else some (Array.ofFn (fun a : Fin B => Array.ofFn (fun b : Fin B =>
    min (matrixGet M a.val b.val)
      (matrixGet M a.val i + w + matrixGet M j b.val))))

def addEdges (B : Nat) : RawMatrix → List (Nat × Nat × Int) → Option RawMatrix
  | M, [] => some M
  | M, (i, j, w) :: tail => do
    let next ← closedEdge B M i j w
    addEdges B next tail

def previous (B o : Nat) : Nat := (o + B - 1) % B

def arcLower (B : Nat) (M : RawMatrix) (o : Nat) : Int :=
  -matrixGet M o (previous B o) + (if o = 0 then D else 0)

def endpointCap (low : Int) : Int :=
  (List.range 10).foldl
    (fun c i => min c (Int.ediv (intercepts.getD i 0 * D - slopes.getD i 0 * low + 999999) 1000000)) CO

def neighborList (B : Nat) (ns : List Nat) : List Nat :=
  (List.range B).filter (fun i => decide (i ∈ ns))

def longestGap (B : Nat) (ns : List Nat) : Nat :=
  ns.foldl (fun largest o =>
    max largest (((List.range' 1 B).find? (fun g => decide ((o + g) % B ∈ ns))).getD B)) 0

def anchorList (B : Nat) (ns : List Nat) : List Nat :=
  (List.range B).filter (fun i =>
    ns.any (fun o => decide (i = previous B o ∨ i = o)))

def endpointCaps (B : Nat) (ns : List Nat) (M : RawMatrix) (i : Nat) : Int :=
  ns.foldl (fun c o => if i = previous B o ∨ i = o then
    min c (endpointCap (arcLower B M o)) else c) CO

def tighteningPairs : List Nat → List (Nat × Nat)
  | [] => []
  | i :: tail => tail.map (fun j => (i, j)) ++ tighteningPairs tail

def pairEdges (M : RawMatrix) (caps : Nat → Int) (ij : Nat × Nat) :
    Option (List (Nat × Nat × Int)) :=
  let i := ij.1
  let j := ij.2
  let c := Int.ediv (caps i + caps j + 1) 2
  let fw := matrixGet M i j < D - c
  let bw := matrixGet M j i + D < D - c
  if fw ∧ bw then none else
    some ((if fw then [(i, j, c)] else []) ++ (if bw then [(j, i, c - D)] else []))

def tighteningEdges (M : RawMatrix) (caps : Nat → Int) :
    List (Nat × Nat) → Option (List (Nat × Nat × Int))
  | [] => some []
  | ij :: rest => do
    let first ← pairEdges M caps ij
    let tail ← tighteningEdges M caps rest
    return first ++ tail

def tightenRound (B : Nat) (ns anchors : List Nat) (M : RawMatrix) : Option RawMatrix :=
  if ns.any (fun o => decide (endpointCap (arcLower B M o) < 0)) then none
  else do
    let edges ← tighteningEdges M (endpointCaps B ns M) (tighteningPairs anchors)
    addEdges B M edges

def tightenRounds (B : Nat) (ns anchors : List Nat) : Nat → RawMatrix → Option RawMatrix
  | 0, M => some M
  | count + 1, M => do
    let next ← tightenRound B ns anchors M
    if next = M then return M else tightenRounds B ns anchors count next

def liftedLower (B : Nat) (M : RawMatrix) (a b : Nat) : Int :=
  -matrixGet M (b % B) (a % B) + (((b / B : Nat) : Int) - ((a / B : Nat) : Int)) * D

def transportValue (laa lab lba lbb qi qj x : Int) : Int :=
  x * laa + (qi + 2 * D - x) * lab + (qi - x) * lba + (qj - qi + x) * lbb

def pairIndices (B oi oj : Nat) : Nat × Nat × Nat × Nat :=
  let ends := if oj - oi > B / 2 then (oj, oi + B) else (oi, oj)
  (ends.1 + B - 1, ends.1 + B, ends.2 + B - 1, ends.2 + B)

def pairAllowed (B : Nat) (M : RawMatrix) (oi oj : Nat) : Bool :=
  let idx := pairIndices B oi oj
  let a := idx.1
  let b := idx.2.1
  let c := idx.2.2.1
  let d := idx.2.2.2
  let laa := liftedLower B M a b
  let lab := liftedLower B M a d
  let lba := liftedLower B M c b
  let lbb := liftedLower B M c d
  prices.all (fun pi => prices.all (fun pj =>
    decide (max
      (transportValue laa lab lba lbb pi.2 pj.2 (max 0 (pi.2 - pj.2)))
      (transportValue laa lab lba lbb pi.2 pj.2 pi.2) ≤ (pi.1 + pj.1) * D)))

def pairsAllowed (B : Nat) (M : RawMatrix) (ns : List Nat) : Bool :=
  (tighteningPairs ns).all (fun (oi, oj) => pairAllowed B M oi oj)

def originChoice (B : Nat) (neighbors : List Nat) (base : RawMatrix) : Bool :=
  let ns := neighborList B neighbors
  if ns.isEmpty then true
  else if B - longestGap B ns + 1 > B - 9 then false
  else if (B : Int) * A - (ns.length : Int) * (A - AO) < D then false
  else
    let initial := ns.map (fun o =>
      (previous B o, o, AO - (if o = 0 then D else 0)))
    match addEdges B base initial with
    | none => false
    | some M =>
      match tightenRounds B ns (anchorList B ns) 12 M with
      | none => false
      | some final => pairsAllowed B final ns

def originAccept (B : Nat) (neighbors : Array (List Nat)) (base : RawMatrix) : Bool :=
  decide (12 ≤ B ∧ B ≤ 14 ∧ base.size = B ∧
    (∀ i : Fin B, (base.getD i.val #[]).size = B)) &&
    neighbors.all (fun ns => ns.all (fun i => decide (i < B))) &&
    neighbors.any (fun ns => originChoice B ns base)

/-! ### Bitmask irredundancy & literal matching (compiled native C) -/

def popcount20Aux (mask : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | r + 1, acc =>
      let bit := 20 - (r + 1)
      popcount20Aux mask r (if mask.testBit bit then acc + 1 else acc)

def popcount20 (mask : Nat) : Nat := popcount20Aux mask 20 0

def tripleKey (a b c : Nat) : Nat :=
  let lo := min a (min b c)
  let hi := max a (max b c)
  400 * lo + 20 * (a + b + c - lo - hi) + hi

def markFaces (init : Array Bool) (faces : Array (Nat × Nat × Nat)) : Array Bool :=
  faces.foldl (fun arr t =>
    let (a, b, c) := t
    if a < 20 && b < 20 && c < 20 then arr.set! (tripleKey a b c) true else arr) init

def checkDegAux (B : Nat) (coreAdj annAdj : Array Nat) : Nat → Bool
  | 0 => true
  | r + 1 =>
      let v := 20 - (r + 1)
      let ok := if B ≤ v then decide (4 ≤ popcount20 ((coreAdj.getD v 0) ||| (annAdj.getD v 0))) else true
      ok && checkDegAux B coreAdj annAdj r

def checkCliqueC (present : Array Bool) (a b mab : Nat) : Nat → Bool
  | 0 => true
  | r + 1 =>
      let c := 20 - (r + 1)
      let ok := if b < c && mab.testBit c then present.getD (400 * a + 20 * b + c) false else true
      ok && checkCliqueC present a b mab r

def checkCliqueB (adj : Array Nat) (present : Array Bool) (a ma : Nat) : Nat → Bool
  | 0 => true
  | r + 1 =>
      let b := 20 - (r + 1)
      let ok := if a < b && ma.testBit b then
        checkCliqueC present a b (ma &&& adj.getD b 0) (20 - (b + 1))
      else true
      ok && checkCliqueB adj present a ma r

def checkCliqueA (adj : Array Nat) (present : Array Bool) : Nat → Bool
  | 0 => true
  | r + 1 =>
      let a := 20 - (r + 1)
      let ma := adj.getD a 0
      checkCliqueB adj present a ma (20 - (a + 1)) && checkCliqueA adj present r

def irredundantBitmask (B : Nat) (coreAdj annAdj : Array Nat)
    (coreFaces annFaces : Array (Nat × Nat × Nat)) : Bool :=
  if !checkDegAux B coreAdj annAdj 20 then false
  else
    let adj := Array.ofFn (n := 20) fun v => (coreAdj.getD v.val 0) ||| (annAdj.getD v.val 0)
    let present := markFaces (markFaces (Array.replicate 8000 false) coreFaces) annFaces
    checkCliqueA adj present 20

def mergeFacesSorted (coreFaces annFaces : Array (Nat × Nat × Nat)) : Array (Nat × Nat × Nat) := Id.run do
  let mut present := Array.replicate 8000 false
  let mut codes : List Nat := []
  for (a, b, c) in coreFaces do
    if a < 20 && b < 20 && c < 20 then
      let k := tripleKey a b c
      if !(present.getD k false) then
        present := present.set! k true
        codes := k :: codes
  for (a, b, c) in annFaces do
    if a < 20 && b < 20 && c < 20 then
      let k := tripleKey a b c
      if !(present.getD k false) then
        present := present.set! k true
        codes := k :: codes
  let sorted := codes.mergeSort (fun x y => decide (x ≤ y))
  return (sorted.map (fun k => (k / 400, k / 20 % 20, k % 20))).toArray

def selectEdge (B : Nat) (faces : Array (Nat × Nat × Nat)) : Nat × Bool := Id.run do
  let mut degree := Array.replicate 20 0
  for (a, b, c) in faces do
    degree := degree.set! a (degree.getD a 0 + 1)
    degree := degree.set! b (degree.getD b 0 + 1)
    degree := degree.set! c (degree.getD c 0 + 1)
  let mut best := 0
  let mut edge := (0, false)
  for v in List.range B do
    let left := degree.getD ((v + B - 1) % B) 0
    let right := degree.getD ((v + 1) % B) 0
    let score := 32 * degree.getD v 0 + max left right
    if best < score then
      best := score
      edge := (v, decide (right < left))
  return edge

def edgeIndex (a b : Nat) : Nat := 20 * min a b + max a b

def ranksOf (order : Array Nat) : Array Nat := Id.run do
  let mut ranks := Array.replicate 20 20
  for i in List.range order.size do
    let v := order.getD i 20
    if v < 20 then ranks := ranks.set! v i
  return ranks

def rooted (B : Nat) (faces : Array (Nat × Nat × Nat)) (start : Nat) (back : Bool) :
    Option (Nat × Array Nat) := do
  if B < 3 ∨ 20 < B then none else
    let mut order := ((List.range B).map (fun i =>
      if back then (start + B - i) % B else (start + i) % B)).toArray
    let mut next := [(order.getD 0 20, order.getD 1 20)]
    let mut visited := Array.replicate faces.size false
    let mut incident : Array (List (Nat × Nat)) := Array.replicate 400 []
    for j in List.range faces.size do
      let (a, b, c) := faces.getD j (20, 20, 20)
      for (v, w, t) in [(a, b, c), (a, c, b), (b, c, a)] do
        let e := edgeIndex v w
        incident := incident.set! e ((j, t) :: incident.getD e [])
    for _ in List.range (2 * faces.size + 1) do
      match next with
      | [] => break
      | (a, b) :: rest =>
        next := rest
        match (incident.getD (edgeIndex a b) []).find? (fun pair => !(visited.getD pair.1 true)) with
        | none => pure ()
        | some (j, c) =>
          visited := visited.set! j true
          if !(order.contains c) then order := order.push c
          next := (a, c) :: (c, b) :: next
    if order.size != 20 || !(visited.all id) then return ← none
    let ranks := ranksOf order
    let codes := (List.range faces.size).map fun j =>
      let (a, b, c) := faces.getD j (20, 20, 20)
      let x := ranks.getD a 20
      let y := ranks.getD b 20
      let z := ranks.getD c 20
      let lo := min x (min y z)
      let hi := max x (max y z)
      400 * lo + 20 * (x + y + z - lo - hi) + hi
    let key := (codes.mergeSort (fun a b => decide (a ≤ b))).foldl (fun acc v => 8000 * acc + v) B
    return (key, order)

def keySearch (entries : Array Nat) (key : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, lo, hi => do
    if hi ≤ lo then return ← none
    let mid := (lo + hi) / 2
    let value ← entries[mid]?
    let k := value / 8388608
    if k = key then return value % 8388608
    if k < key then keySearch entries key fuel (mid + 1) hi
    else keySearch entries key fuel lo mid

def attemptNative (entries : Array Nat) (targetBounds : Array Nat)
    (targetFaces : Array (Array (Nat × Nat × Nat)))
    (B : Nat) (faces : Array (Nat × Nat × Nat)) : Option (Nat × Array Nat) := do
  let (start, back) := selectEdge B faces
  let (key, sourceOrder) ← rooted B faces start back
  let addr ← keySearch entries key 40 0 entries.size
  let index := addr / 32
  let tB ← targetBounds[index]?
  let tF ← targetFaces[index]?
  let (targetKey, targetOrder) ← rooted tB tF (addr % 32 / 2) (decide (addr % 2 = 1))
  if targetKey != key then return ← none
  let ranks := ranksOf sourceOrder
  let perm := Array.ofFn fun v : Fin 20 => targetOrder.getD (ranks.getD v.val 20) 20
  return (index, perm)

def checkBijective (n : Nat) (f : Nat → Nat) : Bool := Id.run do
  let mut seen := Array.replicate n false
  for i in List.range n do
    let y := f i
    if y ≥ n then return false
    if seen.getD y false then return false
    seen := seen.set! y true
  return true

def checkMatchNative (entries : Array Nat) (targetBounds : Array Nat)
    (targetFaces : Array (Array (Nat × Nat × Nat)))
    (B : Nat) (srcFaces : Array (Nat × Nat × Nat)) : Bool := Id.run do
  let n := B - 1
  if B != n + 1 || !(12 ≤ B && B ≤ 14) then return false
  let F := 37 - n
  if srcFaces.size != F then return false
  for (a, b, c) in srcFaces do
    if !(a < 20 && b < 20 && c < 20) then return false
  let some (idx, perm) := attemptNative entries targetBounds targetFaces B srcFaces | return false
  let some tB := targetBounds[idx]? | return false
  let some tFaces := targetFaces[idx]? | return false
  if tB != B || tFaces.size != F then return false
  for (a, b, c) in tFaces do
    if !(a < 20 && b < 20 && c < 20) then return false
  if perm.size != 20 then return false
  for i in List.range 20 do
    if !(perm.getD i 20 < 20) then return false
  for i in List.range B do
    if !(perm.getD i 20 < B) then return false
  -- Bijectivity of center (20) and owner (B)
  if !checkBijective 20 (fun i => perm.getD i 20) then return false
  if !checkBijective B (fun i => perm.getD i 20) then return false
  -- Reflected cycle check
  let reflected := decide (perm.getD 1 20 ≠ (perm.getD 0 20 + 1) % B)
  for i in List.range B do
    let nextI := (i + 1) % B
    let oi := perm.getD i 20
    let expected := if reflected then (oi + B - 1) % B else (oi + 1) % B
    if perm.getD nextI 20 != expected then return false
  -- Target triple keys + face bijection + slot bijection
  let mut tKeyMap : Array Nat := Array.replicate 8000 F
  for g in List.range F do
    let (a, b, c) := tFaces.getD g (20, 20, 20)
    tKeyMap := tKeyMap.set! (tripleKey a b c) g
  let mut faceSeen := Array.replicate F false
  for f in List.range F do
    let (a, b, c) := srcFaces.getD f (20, 20, 20)
    let pa := perm.getD a 20
    let pb := perm.getD b 20
    let pc := perm.getD c 20
    let g := tKeyMap.getD (tripleKey pa pb pc) F
    if g ≥ F then return false
    if faceSeen.getD g false then return false
    faceSeen := faceSeen.set! g true
    let (ta, tb, tc) := tFaces.getD g (20, 20, 20)
    -- Check (pa, pb, pc) is a permutation of (ta, tb, tc)
    let ok :=
      (pa == ta && pb == tb && pc == tc) ||
      (pa == ta && pb == tc && pc == tb) ||
      (pa == tb && pb == ta && pc == tc) ||
      (pa == tb && pb == tc && pc == ta) ||
      (pa == tc && pb == ta && pc == tb) ||
      (pa == tc && pb == tb && pc == ta)
    if !ok then return false
  return true

def windowsAdd (B : Nat) (M : RawMatrix) (firstOwner : Int) (span : Nat) (cap : Int) :
    Option RawMatrix :=
  if ¬ (0 < B ∧ span < B ∧ 0 ≤ cap) then none else
  let i := (Int.emod (firstOwner - 1) (B : Int)).toNat
  let j := (Int.emod (firstOwner + (span : Int)) (B : Int)).toNat
  let turn := Int.ediv (firstOwner + (span : Int)) (B : Int) - Int.ediv (firstOwner - 1) (B : Int)
  closedEdge B M i j (cap - turn * D)

structure WinState where
  matrix : RawMatrix
  position : Nat
  previous : Nat
  first : Nat

def windowsCapStep (B : Nat) (state : WinState) (removed : Nat) : Option WinState := do
  let advance := removed + 1
  let M ← if 0 < removed then
    windowsAdd B state.matrix state.position advance C4 else some state.matrix
  let M ← if 0 < state.previous then
    windowsAdd B M ((state.position : Int) - (state.previous : Int))
      (state.previous + advance) C6 else some M
  return ⟨M, state.position + advance, advance,
    if state.first = 0 then advance else state.first⟩

def windowsProcessCaps (B : Nat) : WinState → List Nat → Option WinState
  | state, [] => some state
  | state, r :: rest => do
      let next ← windowsCapStep B state r
      windowsProcessCaps B next rest

def windowsChild (B : Nat) (state : WinState) (fanWeight : Nat) (removed : List Nat) : Option WinState := do
  let M ← windowsAdd B state.matrix state.position fanWeight C6
  windowsProcessCaps B ⟨M, state.position, state.previous, state.first⟩ removed

def windowsClose (B : Nat) (state : WinState) : Option RawMatrix :=
  if state.position = B ∧ 0 < state.previous ∧ 0 < state.first then
    windowsAdd B state.matrix ((B : Int) - (state.previous : Int))
      (state.previous + state.first) C6
  else none

def windowsBase (B : Nat) : Option RawMatrix :=
  if (B : Int) * A < D then none else
  some (Array.ofFn (fun i : Fin B => Array.ofFn (fun j : Fin B =>
    if i.val = j.val then 0 else
      min ((((j.val + B - i.val) % B : Nat) : Int) * A) D -
        (if j.val < i.val then D else 0))))

def allRangeAux (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | m + 1 => allRangeAux p m && p m

def allRange (n : Nat) (p : Nat → Bool) : Bool :=
  allRangeAux p n

def all2D (r c : Nat) (p : Nat → Nat → Bool) : Bool :=
  allRange r (fun i => allRange c (fun j => p i j))

def windowCheckRowsNative (B : Nat) (optWeights : Array Nat) (optRemoved : Array (List Nat))
    (accept : List Nat → RawMatrix → Bool) :
    Nat → Nat → WinState → List Nat → Bool
  | 0, remaining, state, chosen =>
      if remaining = 0 then
        match windowsClose B state with
        | none => true
        | some M => accept chosen.reverse M
      else true
  | slots + 1, remaining, state, chosen =>
      allRange optWeights.size fun idx =>
        let w := optWeights.getD idx 0
        if w ≤ remaining then
          match windowsChild B state w (optRemoved.getD idx []) with
          | none => true
          | some next =>
              windowCheckRowsNative B optWeights optRemoved accept
                slots (remaining - w) next (idx :: chosen)
        else true

/-! ### Part 2: Sparse 102x102 rational interval matrix congruence positivity check -/

abbrev Bounds := Rat × Rat

def ratLe (a b : Rat) : Bool := !Rat.blt b a
def ratLt (a b : Rat) : Bool := Rat.blt a b
def ratAbs (a : Rat) : Rat := if Rat.blt a 0 then Rat.neg a else a

def addB (a b : Bounds) : Bounds := (a.1 + b.1, a.2 + b.2)
def negB (a : Bounds) : Bounds := (Rat.neg a.2, Rat.neg a.1)
def subB (a b : Bounds) : Bounds := (a.1 + Rat.neg b.2, a.2 + Rat.neg b.1)

def mulB (a b : Bounds) : Bounds :=
  let p1 := a.1 * b.1
  let p2 := a.1 * b.2
  let p3 := a.2 * b.1
  let p4 := a.2 * b.2
  (min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4))

def scaleB (a : Bounds) (q : Rat) : Bounds :=
  mulB a (q, q)

def absUpperB (a : Bounds) : Rat :=
  max (ratAbs a.1) (ratAbs a.2)

def isZeroB (a : Bounds) : Bool := a.1 == 0 && a.2 == 0

def sumRatAux (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | m + 1 => sumRatAux f m + f m

def sumRatRange (n : Nat) (f : Nat → Rat) : Rat :=
  sumRatAux f n

def addMatEntry (M : Array (Array Bounds)) (i j : Nat) (delta : Bounds) : Array (Array Bounds) :=
  if hi : i < M.size then
    let row := M[i]
    if hj : j < row.size then
      M.set i (row.set j (addB row[j] delta))
    else M
  else M

def addOuterRow (M : Array (Array Bounds)) (we : Bounds) (row : List (Nat × Bounds)) :
    Array (Array Bounds) :=
  row.foldl (fun M1 (i, ri) =>
    let wri := mulB we ri
    row.foldl (fun M2 (j, rj) => addMatEntry M2 i j (mulB wri rj)) M1) M

def gramSparseAux (w : Array Bounds) (rows : Array (List (Nat × Bounds))) :
    Nat → Array (Array Bounds) → Array (Array Bounds)
  | 0, M => M
  | r + 1, M =>
      let e := w.size - (r + 1)
      gramSparseAux w rows r (addOuterRow M (w.getD e (0, 0)) (rows.getD e []))

def gramSparse (nC : Nat) (w : Array Bounds) (rows : Array (List (Nat × Bounds))) :
    Array (Array Bounds) :=
  gramSparseAux w rows w.size (Array.replicate nC (Array.replicate nC ((0 : Rat), (0 : Rat))))

def rodRowSparse (u v axis : Nat) : List (Nat × Bounds) :=
  if u != 0 && v != 0 && u == v then []
  else
    (if u != 0 then [(2 * (u - 1) + axis, (1, 1))] else []) ++
    (if v != 0 then [(2 * (v - 1) + axis, (-1, -1))] else [])

def rodJacSparse (u v : Nat) (dx dy : Bounds) : List (Nat × Bounds) :=
  if u != 0 && v != 0 && u == v then []
  else
    let dx2 := scaleB dx 2
    let dy2 := scaleB dy 2
    let ndx2 := scaleB (negB dx) 2
    let ndy2 := scaleB (negB dy) 2
    (if u != 0 then [(2 * (u - 1), dx2), (2 * (u - 1) + 1, dy2)] else []) ++
    (if v != 0 then [(2 * (v - 1), ndx2), (2 * (v - 1) + 1, ndy2)] else [])

def anchorRowSparse (a axis : Nat) : List (Nat × Bounds) :=
  [(2 * a + axis, (1, 1))]

def anchorJacSparse (a : Nat) (zx zy : Bounds) : List (Nat × Bounds) :=
  [(2 * a, scaleB zx 2), (2 * a + 1, scaleB zy 2)]

def buildAugmentedMatrixBounds (edges : Array (Nat × Nat))
    (zb : Array (Bounds × Bounds)) (wb mb : Array Bounds) : Array (Array Bounds) :=
  let lx := edges.map fun (u, v) => rodRowSparse u v 0
  let ly := edges.map fun (u, v) => rodRowSparse u v 1
  let kx := Array.ofFn fun a : Fin 12 => anchorRowSparse a.val 0
  let ky := Array.ofFn fun a : Fin 12 => anchorRowSparse a.val 1
  let rj := edges.map fun (u, v) =>
    let zu := zb.getD u ((0, 0), (0, 0))
    let zv := zb.getD v ((0, 0), (0, 0))
    rodJacSparse u v (subB zu.1 zv.1) (subB zu.2 zv.2)
  let aj := Array.ofFn fun a : Fin 12 =>
    let za := zb.getD (a.val + 1) ((0, 0), (0, 0))
    anchorJacSparse a.val za.1 za.2
  let w2 := wb.map fun w => mulB w w
  let nu : Rat := Rat.divInt 9 1000
  let nu2 : Bounds := (nu * nu, nu * nu)
  let nuArr := Array.replicate 12 nu2
  let oneArr := Array.replicate 12 ((1 : Rat), (1 : Rat))
  let g1 := gramSparse 102 wb lx
  let g2 := gramSparse 102 wb ly
  let g3 := gramSparse 102 mb kx
  let g4 := gramSparse 102 mb ky
  let g5 := gramSparse 102 w2 rj
  let g6 := gramSparse 102 nuArr aj
  let g7 := gramSparse 102 oneArr kx
  let g8 := gramSparse 102 oneArr ky
  let gamma : Rat := 200
  let lam : Rat := Rat.divInt 11 25000
  Array.ofFn fun i : Fin 102 => Array.ofFn fun j : Fin 102 =>
    let rd (M : Array (Array Bounds)) : Bounds := (M.getD i.val #[]).getD j.val (0, 0)
    let a1 := addB (addB (addB (rd g1) (rd g2)) (rd g3)) (rd g4)
    let a2 := scaleB (addB (rd g5) (rd g6)) gamma
    let a3 := scaleB (addB (rd g7) (rd g8)) lam
    subB (addB a1 a2) a3

def leftEntryAux (cong : Array (Array Rat)) (H : Array (Array Bounds)) (i j : Nat) :
    Nat → Bounds → Bounds
  | 0, acc => acc
  | k + 1, acc =>
      let s := (cong.getD k #[]).getD i 0
      if s == 0 then leftEntryAux cong H i j k acc
      else
        let hkj := (H.getD k #[]).getD j (0, 0)
        if isZeroB hkj then leftEntryAux cong H i j k acc
        else leftEntryAux cong H i j k (addB acc (mulB (s, s) hkj))

def leftProductNative (n : Nat) (cong : Array (Array Rat)) (H : Array (Array Bounds)) :
    Array (Array Bounds) :=
  Array.ofFn fun i : Fin n =>
    Array.ofFn fun j : Fin n =>
      leftEntryAux cong H i.val j.val (i.val + 1) (0, 0)

def rightEntryAux (li : Array Bounds) (cong : Array (Array Rat)) (j : Nat) :
    Nat → Bounds → Bounds
  | 0, acc => acc
  | k + 1, acc =>
      let s := (cong.getD k #[]).getD j 0
      if s == 0 then rightEntryAux li cong j k acc
      else
        let lik := li.getD k (0, 0)
        if isZeroB lik then rightEntryAux li cong j k acc
        else rightEntryAux li cong j k (addB acc (mulB lik (s, s)))

def rightProductNative (n : Nat) (L : Array (Array Bounds)) (cong : Array (Array Rat)) :
    Array (Array Bounds) :=
  Array.ofFn fun i : Fin n =>
    let li := L.getD i.val #[]
    Array.ofFn fun j : Fin n =>
      rightEntryAux li cong j.val (j.val + 1) (0, 0)

def checkIntervalPositiveNative (n : Nat) (H : Array (Array Bounds))
    (cong : Array (Array Rat)) (leftB : Array (Array Bounds)) : Bool :=
  let triOk := all2D n n fun i j =>
    if j < i then (cong.getD i #[]).getD j 0 == 0 else true
  let diagOk := allRange n fun i => (cong.getD i #[]).getD i 0 != 0
  if !(triOk && diagOk) then false else
  let lp := leftProductNative n cong H
  let encOk := all2D n n fun i j =>
    let lb := (leftB.getD i #[]).getD j (0, 0)
    let p := (lp.getD i #[]).getD j (0, 0)
    ratLe lb.1 p.1 && ratLe p.2 lb.2
  if !encOk then false else
  let rp := rightProductNative n leftB cong
  allRange n fun i =>
    let rowSum := sumRatRange n fun j =>
      if i == j then 0
      else max (absUpperB ((rp.getD i #[]).getD j (0, 0)))
               (absUpperB ((rp.getD j #[]).getD i (0, 0)))
    ratLt rowSum ((rp.getD i #[]).getD i (0, 0)).1

end DiskCovering.N20.Classification.NativeKernel

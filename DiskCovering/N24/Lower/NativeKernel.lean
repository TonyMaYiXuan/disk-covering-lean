module

@[expose] public section

/-! Pure `Init`-only compiled computational kernels for N24:
1. Bernstein positive-definiteness & rod-cap row checker (`AllIndices`).
2. B13 nine-rim core enumeration bitmask search (`B13.CoreCatalogue`).
3. B15 radial tangent / simplex-split rational checker (`B15.Split.Checks`, `SixPriceSound`).
-/

namespace DiskCovering.N24.Lower.NativeKernel

/-! ## Part 1: Bernstein Row Checker & Exact Integer Hermitian Schur -/

def trigScale : Int := 100000000
def safety : Int := 100000000000000
def rodLimit : Int := 270700000000000000

def hView (t : Array (Array Int)) (i j : Nat) : Int :=
  (t.getD i #[]).getD j 0

def hActive (A B : Array (Array Int)) (k j : Nat) : Bool :=
  decide (k < j) && (hView A k j != 0 || hView B k j != 0)

def hActiveCountAux (n : Nat) (A B : Array (Array Int)) (k : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | r + 1, acc =>
      let j := n - (r + 1)
      hActiveCountAux n A B k r (if hActive A B k j then acc + 1 else acc)

def hActiveCount (n : Nat) (A B : Array (Array Int)) (k : Nat) : Nat :=
  hActiveCountAux n A B k n 0

def checkZeroRowAux (n : Nat) (A B : Array (Array Int)) (k : Nat) : Nat → Bool
  | 0 => true
  | r + 1 =>
      let j := n - (r + 1)
      (if k < j then hView A k j == 0 && hView B k j == 0 else true) &&
        checkZeroRowAux n A B k r

def checkZeroRow (n : Nat) (A B : Array (Array Int)) (k : Nat) : Bool :=
  checkZeroRowAux n A B k n

def elimA (A B : Array (Array Int)) (k : Nat) (p : Int) (cnt i j : Nat) : Int :=
  if i ≤ k || j ≤ k then 0
  else if i == j then
    if hActive A B k i then
      let aki := hView A k i
      let bki := hView B k i
      hView A i i - Int.ediv (aki * aki + bki * bki + p - 1) p - 2 * Int.ofNat (cnt - 1)
    else hView A i i
  else if hActive A B k i && hActive A B k j then
    if i < j then
      hView A i j - Int.ediv (hView A k i * hView A k j + hView B k i * hView B k j) p
    else
      hView A j i - Int.ediv (hView A k j * hView A k i + hView B k j * hView B k i) p
  else hView A i j

def elimB (A B : Array (Array Int)) (k : Nat) (p : Int) (i j : Nat) : Int :=
  if i ≤ k || j ≤ k then 0
  else if i == j then 0
  else if hActive A B k i && hActive A B k j then
    if i < j then
      hView B i j - Int.ediv (hView A k i * hView B k j - hView B k i * hView A k j) p
    else
      -(hView B j i - Int.ediv (hView A k j * hView B k i - hView B k j * hView A k i) p)
  else hView B i j

def runSchur (n : Nat) (k : Nat) (st : Array (Array Int) × Array (Array Int)) : Bool :=
  if k < n then
    let A := st.1
    let B := st.2
    let p := hView A k k
    if p == 0 then
      if checkZeroRow n A B k then runSchur n (k + 1) st else false
    else if 0 < p then
      let cnt := hActiveCount n A B k
      let A' := Array.ofFn (n := n) fun i => Array.ofFn (n := n) fun j => elimA A B k p cnt i.val j.val
      let B' := Array.ofFn (n := n) fun i => Array.ofFn (n := n) fun j => elimB A B k p i.val j.val
      runSchur n (k + 1) (A', B')
    else false
  else true
termination_by n - k

def zeroMat (n : Nat) : Array (Array Int) :=
  Array.replicate n (Array.replicate n 0)

def checkSymmetricAux (n : Nat) (A : Array (Array Int)) : Nat → Bool
  | 0 => true
  | r + 1 =>
      let i := n - (r + 1)
      let rec goJ : Nat → Bool
        | 0 => true
        | s + 1 =>
            let j := n - (s + 1)
            (hView A i j == hView A j i) && goJ s
      goJ n && checkSymmetricAux n A r

def checkPositive14 (A : Array (Array Int)) (margin : Int) : Bool :=
  if 0 < margin then
    let M := Array.ofFn (n := 14) fun i => Array.ofFn (n := 14) fun j =>
      if i.val == j.val then hView A i.val j.val - margin else hView A i.val j.val
    checkSymmetricAux 14 M 14 && runSchur 14 0 (M, zeroMat 14)
  else false

def mult5 (a b c d e mask : Nat) : Nat :=
  (if mask.testBit a then 1 else 0) +
  (if mask.testBit b then 1 else 0) +
  (if mask.testBit c then 1 else 0) +
  (if mask.testBit d then 1 else 0) +
  (if mask.testBit e then 1 else 0)

def trigAt5 (trig : Array (Int × Int)) (a b c d e : Nat) (ph : Nat × Nat × Nat) : Int × Int :=
  trig.getD (ph.1 * 36 + 6 * mult5 a b c d e ph.2.1 + mult5 a b c d e ph.2.2) (0, 0)

def roundedLow (v : Int × Int × Int) (cs : Int × Int) : Int :=
  v.1 * cs.1 + v.2.1 * cs.2 - v.2.2 * trigScale

def roundedHigh (v : Int × Int × Int) (cs : Int × Int) : Int :=
  v.1 * cs.1 + v.2.1 * cs.2 + v.2.2 * trigScale

def evalModeValues (trig : Array (Int × Int))
    (hessian : Array ((Nat × Nat × Nat) × (Int × Int × Int)))
    (a b c d e : Nat) : Array Int :=
  hessian.map fun m => roundedLow m.2 (trigAt5 trig a b c d e m.1)

def evalCell (v : Array Int) (cell : List (Nat × Int)) : Int :=
  cell.foldl (fun z entry => z + v.getD entry.1 0 * entry.2) 0

def evalMatrixTable (cells : Array (Array (List (Nat × Int)))) (v : Array Int) : Array (Array Int) :=
  cells.map fun row => row.map (evalCell v)

def sumRodTerms (eval : Array (Array (Int × Int × Int) × (Int × Int))) (e : Nat) : Nat → Int → Int
  | 0, acc => acc
  | r + 1, acc =>
      let idx := eval.size - (r + 1)
      let item := eval.getD idx (#[], (0, 0))
      let term := roundedHigh (item.1.getD e (0, 0, 0)) item.2
      sumRodTerms eval e r (acc + term)

def checkRodsAux (eval : Array (Array (Int × Int × Int) × (Int × Int))) : Nat → Bool
  | 0 => true
  | r + 1 =>
      let e := 90 - (r + 1)
      decide (sumRodTerms eval e eval.size 0 ≤ rodLimit) && checkRodsAux eval r

def checkTuple5 (trig : Array (Int × Int))
    (hessian : Array ((Nat × Nat × Nat) × (Int × Int × Int)))
    (scalar : Array ((Nat × Nat × Nat) × Array (Int × Int × Int)))
    (cells : Array (Array (List (Nat × Int))))
    (a b c d e : Nat) : Bool :=
  let v := evalModeValues trig hessian a b c d e
  let A := evalMatrixTable cells v
  if checkPositive14 A safety then
    let eval := scalar.map fun m => (m.2, trigAt5 trig a b c d e m.1)
    checkRodsAux eval 90
  else false

def checkRowLoopM (trig : Array (Int × Int))
    (hessian : Array ((Nat × Nat × Nat) × (Int × Int × Int)))
    (scalar : Array ((Nat × Nat × Nat) × Array (Int × Int × Int)))
    (cells : Array (Array (List (Nat × Int))))
    (a b c d : Nat) : Nat → Bool
  | 0 => true
  | r + 1 =>
      let e := 15 - (r + 1)
      (decide (d > e) || checkTuple5 trig hessian scalar cells a b c d e) &&
        checkRowLoopM trig hessian scalar cells a b c d r

def checkRowLoopL (trig : Array (Int × Int))
    (hessian : Array ((Nat × Nat × Nat) × (Int × Int × Int)))
    (scalar : Array ((Nat × Nat × Nat) × Array (Int × Int × Int)))
    (cells : Array (Array (List (Nat × Int))))
    (a b c : Nat) : Nat → Bool
  | 0 => true
  | r + 1 =>
      let d := 15 - (r + 1)
      (decide (c > d) || checkRowLoopM trig hessian scalar cells a b c d 15) &&
        checkRowLoopL trig hessian scalar cells a b c r

def checkRowLoopK (trig : Array (Int × Int))
    (hessian : Array ((Nat × Nat × Nat) × (Int × Int × Int)))
    (scalar : Array ((Nat × Nat × Nat) × Array (Int × Int × Int)))
    (cells : Array (Array (List (Nat × Int))))
    (a b : Nat) : Nat → Bool
  | 0 => true
  | r + 1 =>
      let c := 15 - (r + 1)
      (decide (b > c) || checkRowLoopL trig hessian scalar cells a b c 15) &&
        checkRowLoopK trig hessian scalar cells a b r

def checkRowLoopJ (trig : Array (Int × Int))
    (hessian : Array ((Nat × Nat × Nat) × (Int × Int × Int)))
    (scalar : Array ((Nat × Nat × Nat) × Array (Int × Int × Int)))
    (cells : Array (Array (List (Nat × Int))))
    (a : Nat) : Nat → Bool
  | 0 => true
  | r + 1 =>
      let b := 15 - (r + 1)
      (decide (a > b) || checkRowLoopK trig hessian scalar cells a b 15) &&
        checkRowLoopJ trig hessian scalar cells a r

def bernsteinRowNative (trig : Array (Int × Int))
    (hessian : Array ((Nat × Nat × Nat) × (Int × Int × Int)))
    (scalar : Array ((Nat × Nat × Nat) × Array (Int × Int × Int)))
    (cells : Array (Array (List (Nat × Int))))
    (i : Nat) : Bool :=
  checkRowLoopJ trig hessian scalar cells i 15

/-! ### Part 1b: Unboxed `Int64` + 128-bit Accumulator & In-Place Real Symmetric Schur -/

def trigScale64 : Int64 := Int64.ofInt trigScale
def i64Pow64 : Int := 18446744073709551616
def trigBound : Int := 200000000
def hessBound : Int := 4200000000
def coeffBound : Int := 4
def scalBound : Int := 10000000000

def inAbsBound (x b : Int) : Bool :=
  decide (-b ≤ x && x ≤ b)

def addI64ToI128 (hi : Int) (lo : UInt64) (x : Int64) : Int × UInt64 :=
  let lo' := lo + x.toUInt64
  let carry : Int := if lo' < lo then 1 else 0
  let xhi : Int := if x < 0 then -1 else 0
  (hi + xhi + carry, lo')

def i128ToInt (hi : Int) (lo : UInt64) : Int :=
  hi * i64Pow64 + Int.ofNat lo.toNat

def roundedLow64 (c s e cs1 cs2 : Int64) : Int64 :=
  c * cs1 + s * cs2 - e * trigScale64

def roundedHigh64 (c s e cs1 cs2 : Int64) : Int64 :=
  c * cs1 + s * cs2 + e * trigScale64

def trigAt5_64 (trig : Array (Int64 × Int64)) (a b c d e : Nat) (ph : Nat × Nat × Nat) : Int64 × Int64 :=
  trig.getD (ph.1 * 36 + 6 * mult5 a b c d e ph.2.1 + mult5 a b c d e ph.2.2) (0, 0)

def evalModeValues64 (trig : Array (Int64 × Int64))
    (hess : Array ((Nat × Nat × Nat) × (Int64 × Int64 × Int64)))
    (a b c d e : Nat) : Array Int64 :=
  hess.map fun m =>
    let cs := trigAt5_64 trig a b c d e m.1
    roundedLow64 m.2.1 m.2.2.1 m.2.2.2 cs.1 cs.2

def evalCell64Aux (v : Array Int64) (cell : Array (Nat × Int64)) : Nat → Int → UInt64 → Int
  | 0, hi, lo => i128ToInt hi lo
  | r + 1, hi, lo =>
      let idx := cell.size - (r + 1)
      let entry := cell.getD idx (0, 0)
      let prod : Int64 := v.getD entry.1 0 * entry.2
      let (hi', lo') := addI64ToI128 hi lo prod
      evalCell64Aux v cell r hi' lo'

def evalCell64 (v : Array Int64) (cell : Array (Nat × Int64)) : Int :=
  evalCell64Aux v cell cell.size 0 0

def fillSymMatRow (v : Array Int64) (rowCells : Array (Array (Nat × Int64)))
    (margin : Int) (i : Nat) : Nat → Array Int → Array Int
  | 0, M => M
  | r + 1, M =>
      let j := 14 - (r + 1)
      if j < i then fillSymMatRow v rowCells margin i r M
      else
        let raw := evalCell64 v (rowCells.getD j #[])
        let val := if i == j then raw - margin else raw
        let M1 := M.set! (i * 14 + j) val
        let M2 := if i == j then M1 else M1.set! (j * 14 + i) val
        fillSymMatRow v rowCells margin i r M2

def buildSymMat14Aux (v : Array Int64) (cells : Array (Array (Array (Nat × Int64))))
    (margin : Int) : Nat → Array Int → Array Int
  | 0, M => M
  | r + 1, M =>
      let i := 14 - (r + 1)
      let M' := fillSymMatRow v (cells.getD i #[]) margin i 14 M
      buildSymMat14Aux v cells margin r M'

def buildSymMat14 (v : Array Int64) (cells : Array (Array (Array (Nat × Int64))))
    (margin : Int) : Array Int :=
  buildSymMat14Aux v cells margin 14 (Array.replicate 196 0)

def schurSymCountAux (M : Array Int) (k : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | r + 1, acc =>
      let j := 14 - (r + 1)
      let acc' := if k < j && M.getD (k * 14 + j) 0 != 0 then acc + 1 else acc
      schurSymCountAux M k r acc'

def schurSymZeroRowAux (M : Array Int) (k : Nat) : Nat → Bool
  | 0 => true
  | r + 1 =>
      let j := 14 - (r + 1)
      (if k < j then M.getD (k * 14 + j) 0 == 0 else true) && schurSymZeroRowAux M k r

def schurSymUpdateRow (rowK : Array Int) (p : Int) (cnt i : Nat) (aki : Int) :
    Nat → Array Int → Array Int
  | 0, M => M
  | r + 1, M =>
      let j := 14 - (r + 1)
      if j < i then schurSymUpdateRow rowK p cnt i aki r M
      else if i == j then
        let old := M.getD (i * 14 + i) 0
        let val := old - Int.ediv (aki * aki + p - 1) p - 2 * Int.ofNat (cnt - 1)
        schurSymUpdateRow rowK p cnt i aki r (M.set! (i * 14 + i) val)
      else
        let akj := rowK.getD j 0
        if akj == 0 then schurSymUpdateRow rowK p cnt i aki r M
        else
          let old := M.getD (i * 14 + j) 0
          let val := old - Int.ediv (aki * akj) p
          let M1 := M.set! (i * 14 + j) val
          let M2 := M1.set! (j * 14 + i) val
          schurSymUpdateRow rowK p cnt i aki r M2

def schurSymUpdateMat (rowK : Array Int) (k : Nat) (p : Int) (cnt : Nat) :
    Nat → Array Int → Array Int
  | 0, M => M
  | r + 1, M =>
      let i := 14 - (r + 1)
      if i ≤ k then schurSymUpdateMat rowK k p cnt r M
      else
        let aki := rowK.getD i 0
        if aki == 0 then schurSymUpdateMat rowK k p cnt r M
        else
          let M' := schurSymUpdateRow rowK p cnt i aki 14 M
          schurSymUpdateMat rowK k p cnt r M'

def runSchurSym14 (k : Nat) (M : Array Int) : Bool :=
  if k < 14 then
    let p := M.getD (k * 14 + k) 0
    if p == 0 then
      if schurSymZeroRowAux M k 14 then runSchurSym14 (k + 1) M else false
    else if 0 < p then
      let cnt := schurSymCountAux M k 14 0
      let rowK := Array.ofFn (n := 14) fun j => M.getD (k * 14 + j.val) 0
      let M' := schurSymUpdateMat rowK k p cnt 14 M
      runSchurSym14 (k + 1) M'
    else false
  else true
termination_by 14 - k

def sumRodTerms64Aux (eval : Array (Array (Int64 × Int64 × Int64) × (Int64 × Int64)))
    (e : Nat) : Nat → Int → UInt64 → Int
  | 0, hi, lo => i128ToInt hi lo
  | r + 1, hi, lo =>
      let idx := eval.size - (r + 1)
      let item := eval.getD idx (#[], (0, 0))
      let v := item.1.getD e (0, 0, 0)
      if v.1 == 0 && v.2.1 == 0 && v.2.2 == 0 then
        sumRodTerms64Aux eval e r hi lo
      else
        let term := roundedHigh64 v.1 v.2.1 v.2.2 item.2.1 item.2.2
        let (hi', lo') := addI64ToI128 hi lo term
        sumRodTerms64Aux eval e r hi' lo'

def checkRods64Aux (eval : Array (Array (Int64 × Int64 × Int64) × (Int64 × Int64))) : Nat → Bool
  | 0 => true
  | r + 1 =>
      let e := 90 - (r + 1)
      decide (sumRodTerms64Aux eval e eval.size 0 0 ≤ rodLimit) && checkRods64Aux eval r

def checkTuple5Fast (trig : Array (Int64 × Int64))
    (hess : Array ((Nat × Nat × Nat) × (Int64 × Int64 × Int64)))
    (scal : Array ((Nat × Nat × Nat) × Array (Int64 × Int64 × Int64)))
    (cells : Array (Array (Array (Nat × Int64))))
    (a b c d e : Nat) : Bool :=
  let v := evalModeValues64 trig hess a b c d e
  let M := buildSymMat14 v cells safety
  if runSchurSym14 0 M then
    let eval := scal.map fun m => (m.2, trigAt5_64 trig a b c d e m.1)
    checkRods64Aux eval 90
  else false

def checkRowFastM (trig : Array (Int64 × Int64))
    (hess : Array ((Nat × Nat × Nat) × (Int64 × Int64 × Int64)))
    (scal : Array ((Nat × Nat × Nat) × Array (Int64 × Int64 × Int64)))
    (cells : Array (Array (Array (Nat × Int64))))
    (a b c d : Nat) : Nat → Bool
  | 0 => true
  | r + 1 =>
      let e := 15 - (r + 1)
      (decide (d > e) || checkTuple5Fast trig hess scal cells a b c d e) &&
        checkRowFastM trig hess scal cells a b c d r

def checkRowFastL (trig : Array (Int64 × Int64))
    (hess : Array ((Nat × Nat × Nat) × (Int64 × Int64 × Int64)))
    (scal : Array ((Nat × Nat × Nat) × Array (Int64 × Int64 × Int64)))
    (cells : Array (Array (Array (Nat × Int64))))
    (a b c : Nat) : Nat → Bool
  | 0 => true
  | r + 1 =>
      let d := 15 - (r + 1)
      (decide (c > d) || checkRowFastM trig hess scal cells a b c d 15) &&
        checkRowFastL trig hess scal cells a b c r

def checkRowFastK (trig : Array (Int64 × Int64))
    (hess : Array ((Nat × Nat × Nat) × (Int64 × Int64 × Int64)))
    (scal : Array ((Nat × Nat × Nat) × Array (Int64 × Int64 × Int64)))
    (cells : Array (Array (Array (Nat × Int64))))
    (a b : Nat) : Nat → Bool
  | 0 => true
  | r + 1 =>
      let c := 15 - (r + 1)
      (decide (b > c) || checkRowFastL trig hess scal cells a b c 15) &&
        checkRowFastK trig hess scal cells a b r

def checkRowFastJ (trig : Array (Int64 × Int64))
    (hess : Array ((Nat × Nat × Nat) × (Int64 × Int64 × Int64)))
    (scal : Array ((Nat × Nat × Nat) × Array (Int64 × Int64 × Int64)))
    (cells : Array (Array (Array (Nat × Int64))))
    (a : Nat) : Nat → Bool
  | 0 => true
  | r + 1 =>
      let b := 15 - (r + 1)
      (decide (a > b) || checkRowFastK trig hess scal cells a b 15) &&
        checkRowFastJ trig hess scal cells a r

def checkInputsBounded (trig : Array (Int × Int))
    (hess : Array ((Nat × Nat × Nat) × (Int × Int × Int)))
    (scal : Array ((Nat × Nat × Nat) × Array (Int × Int × Int)))
    (cells : Array (Array (List (Nat × Int)))) : Bool :=
  trig.all (fun p => inAbsBound p.1 trigBound && inAbsBound p.2 trigBound) &&
  hess.all (fun m => inAbsBound m.2.1 hessBound && inAbsBound m.2.2.1 hessBound && inAbsBound m.2.2.2 hessBound) &&
  scal.all (fun m => m.2.all (fun r => inAbsBound r.1 scalBound && inAbsBound r.2.1 scalBound && inAbsBound r.2.2 scalBound)) &&
  cells.size == 14 &&
  cells.all (fun row => row.size == 14 && row.all (fun cell => cell.all (fun e => inAbsBound e.2 coeffBound))) &&
  (Array.ofFn (n := 14) fun i => Array.ofFn (n := 14) fun j =>
    decide ((cells.getD i.val #[]).getD j.val [] == (cells.getD j.val #[]).getD i.val [])).all
      (fun row => row.all id)

def bernsteinAllFast (trig : Array (Int × Int))
    (hess : Array ((Nat × Nat × Nat) × (Int × Int × Int)))
    (scal : Array ((Nat × Nat × Nat) × Array (Int × Int × Int)))
    (cells : Array (Array (List (Nat × Int)))) : Bool :=
  if checkInputsBounded trig hess scal cells then
    let trig64 := trig.map fun p => (Int64.ofInt p.1, Int64.ofInt p.2)
    let hess64 := hess.map fun m => (m.1, (Int64.ofInt m.2.1, Int64.ofInt m.2.2.1, Int64.ofInt m.2.2.2))
    let scal64 := scal.map fun m => (m.1, m.2.map fun r => (Int64.ofInt r.1, Int64.ofInt r.2.1, Int64.ofInt r.2.2))
    let cells64 := cells.map fun row => row.map fun cell => (cell.map fun e => (e.1, Int64.ofInt e.2)).toArray
    let rec goA : Nat → Bool
      | 0 => true
      | r + 1 =>
          let a := 15 - (r + 1)
          checkRowFastJ trig64 hess64 scal64 cells64 a 15 && goA r
    goA 15
  else false

/-! ## Part 2: B13 Nine-Rim Core Enumeration Bitmask Search -/

def b13EdgeIdx (a b : Nat) : Nat := 11 * a + b

def b13HasBit (lo hi : UInt64) (idx : Nat) : Bool :=
  if idx < 64 then
    ((lo >>> idx.toUInt64) &&& 1) == 1
  else
    ((hi >>> (idx - 64).toUInt64) &&& 1) == 1

def b13SetBit (lo hi : UInt64) (idx : Nat) : UInt64 × UInt64 :=
  if idx < 64 then
    (lo ||| (1 <<< idx.toUInt64), hi)
  else
    (lo, hi ||| (1 <<< (idx - 64).toUInt64))

def b13MaskOfEdges : List (Nat × Nat) → UInt64 × UInt64
  | [] => (0, 0)
  | (a, b) :: rest =>
      let (lo, hi) := b13MaskOfEdges rest
      b13SetBit lo hi (b13EdgeIdx a b)

def b13RimEdges : List (Nat × Nat) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 0)]

def b13RevRimEdges : List (Nat × Nat) :=
  [(1, 0), (2, 1), (3, 2), (4, 3), (5, 4), (6, 5), (7, 6), (8, 7), (0, 8)]

def b13RimMask : UInt64 × UInt64 := b13MaskOfEdges b13RimEdges
def b13RevRimMask : UInt64 × UInt64 := b13MaskOfEdges b13RevRimEdges
def b13HiMask : UInt64 := ((1 : UInt64) <<< 57) - 1

def b13PendingMasks (usedLo usedHi revLo revHi : UInt64) : UInt64 × UInt64 :=
  let pendLo := ((b13RimMask.1 ||| revLo) &&& (~~~usedLo)) &&& (~~~b13RevRimMask.1)
  let pendHi := (((b13RimMask.2 ||| revHi) &&& (~~~usedHi)) &&& (~~~b13RevRimMask.2)) &&& b13HiMask
  (pendLo, pendHi)

def b13CountBitsAux (lo hi : UInt64) : Nat → Nat → Nat
  | 0, acc => acc
  | r + 1, acc =>
      let idx := 121 - (r + 1)
      b13CountBitsAux lo hi r (if b13HasBit lo hi idx then acc + 1 else acc)

def b13CountBits (lo hi : UInt64) : Nat :=
  b13CountBitsAux lo hi 121 0

def b13FirstBitAux (lo hi : UInt64) : Nat → Option (Nat × Nat)
  | 0 => none
  | r + 1 =>
      let idx := 121 - (r + 1)
      if b13HasBit lo hi idx then some (idx / 11, idx % 11)
      else b13FirstBitAux lo hi r

def b13FirstBit (lo hi : UInt64) : Option (Nat × Nat) :=
  if lo == 0 && hi == 0 then none
  else b13FirstBitAux lo hi 121

def b13Keep (pendLo pendHi : UInt64) (inc : Array Nat) (left : Nat) : Bool :=
  if b13CountBits pendLo pendHi > 3 * left then false
  else
    let rec checkUpper : Nat → Bool
      | 0 => true
      | r + 1 =>
          let i := 11 - (r + 1)
          let lim := if i < 9 then 5 else 6
          (inc.getD i 0 ≤ lim) && checkUpper r
    checkUpper 11 &&
      (5 ≤ inc.getD 9 0 + left) &&
      (5 ≤ inc.getD 10 0 + left)

def b13Eligible (usedLo usedHi : UInt64) (a b v : Nat) : Bool :=
  if a == b || a == v || b == v then false
  else
    let badLo := usedLo ||| b13RevRimMask.1
    let badHi := usedHi ||| b13RevRimMask.2
    !(b13HasBit badLo badHi (b13EdgeIdx a b)) &&
      !(b13HasBit badLo badHi (b13EdgeIdx b v)) &&
      !(b13HasBit badLo badHi (b13EdgeIdx v a))

def b13Rank3 (a b c : Nat) : Nat :=
  let (x, y) := if a ≤ b then (a, b) else (b, a)
  let (lo, mid, hi) :=
    if c ≤ x then (c, x, y)
    else if c ≤ y then (x, c, y)
    else (x, y, c)
  lo + (mid * (mid - 1)) / 2 + (hi * (hi - 1) * (hi - 2)) / 6

def b13Act (code v : Nat) : Nat :=
  let flip := code / 18
  let shift := (code / 2) % 9
  if v < 9 then
    (shift + (if flip == 0 then v else 9 - v)) % 9
  else if code % 2 == 0 then v else 19 - v

def b13KeyOfFaces (faces : List (Nat × Nat × Nat)) : Nat :=
  faces.foldl (fun acc t => acc + (1 <<< b13Rank3 t.1 t.2.1 t.2.2)) 0

def b13FaceMask (a b c : Nat) : Nat :=
  (1 <<< a) ||| (1 <<< b) ||| (1 <<< c)

def b13MoveWord (actCode raw : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | r + 1, acc =>
        let v := 11 - (r + 1)
        go r (if raw.testBit v then acc ||| (1 <<< b13Act actCode v) else acc)
  go 11 0

def b13PatternMasks (patterns : Array Int) (patIdx actCode : Nat) : List Nat :=
  let rec go : Nat → List Nat
    | 0 => []
    | r + 1 =>
        let j := 11 - (r + 1)
        let raw := (patterns.getD (patIdx * 11 + j) 0).toNat
        b13MoveWord actCode raw :: go r
  go 11

def b13BinSearch (directory : Array Int) (targetKey : Nat) : Option Int :=
  let rec go (lo hi : Nat) (fuel : Nat) : Option Int :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
        if hi < lo then none
        else
          let mid := (lo + hi) / 2
          let row := directory.getD mid 0
          let midKey := row.toNat / 4096
          if midKey == targetKey then some row
          else if midKey < targetKey then go (mid + 1) hi fuel
          else if mid == 0 then none
          else go lo (mid - 1) fuel
  if directory.size == 0 then none
  else go 0 (directory.size - 1) 20

def b13Lookup (patterns routing directory : Array Int) (faces : List (Nat × Nat × Nat)) : Bool :=
  let key := b13KeyOfFaces faces
  match b13BinSearch directory key with
  | none => false
  | some row =>
      let k := row.toNat % 4096
      if k < 1728 then
        let r := (routing.getD k 0).toNat
        let patIdx := (r / 36) % 52
        let actCode := r % 36
        let fMasks := faces.map fun t => b13FaceMask t.1 t.2.1 t.2.2
        let pMasks := b13PatternMasks patterns patIdx actCode
        fMasks.all (fun m => pMasks.contains m) && pMasks.all (fun m => fMasks.contains m)
      else false

def b13AddEdgePair (usedLo usedHi revLo revHi : UInt64) (a b : Nat) :
    UInt64 × UInt64 × UInt64 × UInt64 :=
  let (uL, uH) := b13SetBit usedLo usedHi (b13EdgeIdx a b)
  let (rL, rH) := b13SetBit revLo revHi (b13EdgeIdx b a)
  (uL, uH, rL, rH)

def b13AddTriangle (usedLo usedHi revLo revHi : UInt64) (inc : Array Nat)
    (a b v : Nat) : UInt64 × UInt64 × UInt64 × UInt64 × Array Nat :=
  let (uL1, uH1, rL1, rH1) := b13AddEdgePair usedLo usedHi revLo revHi a b
  let (uL2, uH2, rL2, rH2) := b13AddEdgePair uL1 uH1 rL1 rH1 b v
  let (uL3, uH3, rL3, rH3) := b13AddEdgePair uL2 uH2 rL2 rH2 v a
  let inc1 := inc.set! a (inc.getD a 0 + 1)
  let inc2 := inc1.set! b (inc1.getD b 0 + 1)
  let inc3 := inc2.set! v (inc2.getD v 0 + 1)
  (uL3, uH3, rL3, rH3, inc3)

def b13AllV (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | r + 1 =>
      let v := 11 - (r + 1)
      f v && b13AllV f r

def b13Search (patterns routing directory : Array Int) :
    Nat → UInt64 → UInt64 → UInt64 → UInt64 → Array Nat → List (Nat × Nat × Nat) → Bool
  | 0, usedLo, usedHi, revLo, revHi, inc, faces =>
      let (pL, pH) := b13PendingMasks usedLo usedHi revLo revHi
      if b13Keep pL pH inc 0 then b13Lookup patterns routing directory faces else true
  | n + 1, usedLo, usedHi, revLo, revHi, inc, faces =>
      let (pL, pH) := b13PendingMasks usedLo usedHi revLo revHi
      if b13Keep pL pH inc (n + 1) then
        match b13FirstBit pL pH with
        | none => true
        | some (a, b) =>
            b13AllV (fun v =>
              if b13Eligible usedLo usedHi a b v then
                let (uL', uH', rL', rH', inc') := b13AddTriangle usedLo usedHi revLo revHi inc a b v
                b13Search patterns routing directory n uL' uH' rL' rH' inc' ((a, b, v) :: faces)
              else true) 11
      else true

def b13CheckAll (patterns routing directory : Array Int) : Bool :=
  b13Search patterns routing directory 11 0 0 0 0 (Array.replicate 11 0) []

/-! ## Part 3: B15 Radial / Simplex-Split Rational Kernel -/

def ratLe (a b : Rat) : Bool := !b.blt a
def ratLt (a b : Rat) : Bool := a.blt b
def ratMin (a b : Rat) : Rat := if ratLe a b then a else b
def ratMax (a b : Rat) : Rat := if ratLe a b then b else a
def ratAbs (a : Rat) : Rat := if ratLe 0 a then a else -a

def ratCeil (q : Rat) : Int :=
  Int.ediv (q.num + Int.ofNat q.den - 1) (Int.ofNat q.den)

def upRat (coeffScale2 : Int) (q : Rat) : Rat :=
  Rat.divInt (ratCeil (q * Rat.ofInt coeffScale2)) coeffScale2

def radCost (loTable hiTable : Array Rat) (q h : Rat) (k : Nat) : Rat :=
  2 * h * (if ratLe 0 h then loTable.getD k 0 else 3) - q * hiTable.getD k 0

def radBestBin (loTable hiTable : Array Rat) (q h : Rat) : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | d + 1, a, b =>
      let m := (a + b) / 2
      let s := min 511 (m + 1)
      if ratLe (radCost loTable hiTable q h m) (radCost loTable hiTable q h s) then
        radBestBin loTable hiTable q h d a m
      else
        radBestBin loTable hiTable q h d s b

def radLocalMin (loTable hiTable : Array Rat) (q h : Rat) (i : Nat) : Bool :=
  let ci := radCost loTable hiTable q h i
  ratLe ci (radCost loTable hiTable q h (min 511 (i + 1))) &&
    ratLe ci (radCost loTable hiTable q h (i - 1))

def radFoldMinAux (loTable hiTable : Array Rat) (q h : Rat) : Nat → Rat → Rat
  | 0, acc => acc
  | r + 1, acc =>
      let k := r
      radFoldMinAux loTable hiTable q h r (ratMin (radCost loTable hiTable q h k) acc)

def radMinPay (loTable hiTable : Array Rat) (q h : Rat) : Rat :=
  let i := radBestBin loTable hiTable q h 9 0 511
  if radLocalMin loTable hiTable q h i then radCost loTable hiTable q h i
  else radFoldMinAux loTable hiTable q h 512 (radCost loTable hiTable q h 0)

def kernel5 (a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 f2 f3 f4 f5 : Rat) : Rat :=
  let u0 := e0 * f0 + e1 * f1
  let u1 := e0 * f1 + e1 * f2
  let u2 := e0 * f2 + e1 * f3
  let u3 := e0 * f3 + e1 * f4
  let u4 := e0 * f4 + e1 * f5
  let w0 := d0 * u0 + d1 * u1
  let w1 := d0 * u1 + d1 * u2
  let w2 := d0 * u2 + d1 * u3
  let w3 := d0 * u3 + d1 * u4
  let x0 := c0 * w0 + c1 * w1
  let x1 := c0 * w1 + c1 * w2
  let x2 := c0 * w2 + c1 * w3
  let y0 := b0 * x0 + b1 * x1
  let y1 := b0 * x1 + b1 * x2
  a0 * y0 + a1 * y1

def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

def rank5 (a b c d e : Nat) : Nat :=
  chooseNat a 1 + chooseNat (b + 1) 2 + chooseNat (c + 2) 3 +
    chooseNat (d + 3) 4 + chooseNat (e + 4) 5

def splitDigits : Nat := 10001 ^ 8

def splitSeedBinSearch (seedWords : Array Int) (key : Nat) : Option Int :=
  let rec go (lo hi : Nat) (fuel : Nat) : Option Int :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
        if hi < lo then none
        else
          let mid := (lo + hi) / 2
          let w := seedWords.getD mid 0
          let midKey := w.toNat / splitDigits
          if midKey == key then some w
          else if midKey < key then go (mid + 1) hi fuel
          else if mid == 0 then none
          else go lo (mid - 1) fuel
  if seedWords.size == 0 then none
  else go 0 (seedWords.size - 1) 20

def splitReference (seedWords : Array Int) (l a b c d e : Nat) : Array Rat :=
  let key := l * 792 + rank5 a b c d e
  match splitSeedBinSearch seedWords key with
  | none => Array.replicate 8 (Rat.divInt 23 10)
  | some w =>
      let rem := w.toNat % splitDigits
      Array.ofFn (n := 8) fun i =>
        let digit := (rem / (10001 ^ i.val)) % 10001
        Rat.divInt (Int.ofNat (20000 + digit)) 10000

def splitSlope (pairEnds : Array (Nat × Nat)) (w co s : Array Rat) (i : Nat) : Rat :=
  let rec go : Nat → Rat → Rat
    | 0, acc => acc
    | r + 1, acc =>
        let p := 28 - (r + 1)
        let lr := pairEnds.getD p (0, 0)
        let l := lr.1
        let ri := lr.2
        let wp := w.getD p 0
        let cp := co.getD p 0
        let sl := s.getD l 0
        let sr := s.getD ri 0
        let t1 := if i == l then wp * (sl - cp * sr) else 0
        let t2 := if i == ri then wp * (sr - cp * sl) else 0
        go r (acc + (t1 + t2))
  go 28 0

def splitLoss (w co : Array Rat) : Rat :=
  let rec go : Nat → Rat → Rat
    | 0, acc => 2 * acc
    | r + 1, acc =>
        let p := 28 - (r + 1)
        let term := w.getD p 0 * ratMax 0 (ratAbs (co.getD p 0) - 1)
        go r (acc + term)
  go 28 0

def splitScore (loTable hiTable : Array Rat) (pairEnds : Array (Nat × Nat))
    (w co s : Array Rat) (costPrice need8 : Rat) : Rat :=
  let rec go : Nat → Rat → Rat
    | 0, acc => acc - splitLoss w co + costPrice * need8
    | r + 1, acc =>
        let i := 8 - (r + 1)
        let h := splitSlope pairEnds w co s i
        go r (acc + (radMinPay loTable hiTable costPrice h - h * s.getD i 0))
  go 8 0

def splitCheckBounds (s : Array Rat) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | r + 1 =>
        let i := 8 - (r + 1)
        let si := s.getD i 0
        ratLe 2 si && ratLe si 3 && go r
  go 8

def splitEvalRow (loTable hiTable : Array Rat) (pairEnds : Array (Nat × Nat))
    (baseCosTable : Array (Array Rat)) (seedWords : Array Int)
    (coeffScale2 : Int) (need8 : Rat) (l : Nat) (costPrice : Rat)
    (w : Array Rat) (A : Array (Array (Rat × Rat))) (a b c d e : Nat) : Bool :=
  let co := Array.ofFn (n := 28) fun p =>
    let rowA := A.getD p.val #[]
    let fa := rowA.getD a (0, 0)
    let fb := rowA.getD b (0, 0)
    let fc := rowA.getD c (0, 0)
    let fd := rowA.getD d (0, 0)
    let fe := rowA.getD e (0, 0)
    let bc := baseCosTable.getD p.val #[]
    upRat coeffScale2
      (kernel5 fa.1 fa.2 fb.1 fb.2 fc.1 fc.2 fd.1 fd.2 fe.1 fe.2
        (bc.getD 0 0) (bc.getD 1 0) (bc.getD 2 0) (bc.getD 3 0) (bc.getD 4 0) (bc.getD 5 0))
  let s := splitReference seedWords l a b c d e
  ratLe 0 costPrice && splitCheckBounds s &&
    ratLe (Rat.divInt 100001 100000) (splitScore loTable hiTable pairEnds w co s costPrice need8)

def splitChance (insideRow : Array Bool) (V : Array (Array Rat)) (i : Nat) (b : Bool) : Rat :=
  let rowV := V.getD i #[]
  let rec go : Nat → Rat → Rat
    | 0, acc => acc
    | r + 1, acc =>
        let k := 8 - (r + 1)
        go r (if insideRow.getD k false == b then acc + rowV.getD k 0 else acc)
  go 8 0

def splitLeafCheck (loTable hiTable : Array Rat) (pairEnds : Array (Nat × Nat))
    (insideTable : Array (Array Bool)) (baseCosTable : Array (Array Rat))
    (netWords modelWords seedWords : Array Int)
    (massScale : Rat) (coeffScale2 : Int) (need8 : Rat)
    (l : Nat) (V : Array (Array Rat)) : Bool :=
  let m := (modelWords.getD l 0).toNat % 18
  let w0 := (netWords.getD (70 * m) 0).toNat
  let w1 := (netWords.getD (70 * m + 1) 0).toNat
  let costPrice := Rat.divInt (Int.ofNat w0) w1
  let w := Array.ofFn (n := 28) fun p =>
    Rat.ofInt (Int.ofNat (netWords.getD (70 * m + 42 + p.val) 0).toNat) / massScale
  let A := Array.ofFn (n := 28) fun p =>
    let ins := insideTable.getD p.val #[]
    Array.ofFn (n := 8) fun i => (splitChance ins V i.val false, splitChance ins V i.val true)
  let rec goE (a b c d : Nat) : Nat → Bool
    | 0 => true
    | r + 1 =>
        let e := 8 - (r + 1)
        (if d ≤ e then
          splitEvalRow loTable hiTable pairEnds baseCosTable seedWords coeffScale2 need8 l costPrice w A a b c d e
        else true) && goE a b c d r
  let rec goD (a b c : Nat) : Nat → Bool
    | 0 => true
    | r + 1 =>
        let d := 8 - (r + 1)
        (if c ≤ d then goE a b c d 8 else true) && goD a b c r
  let rec goC (a b : Nat) : Nat → Bool
    | 0 => true
    | r + 1 =>
        let c := 8 - (r + 1)
        (if b ≤ c then goD a b c 8 else true) && goC a b r
  let rec goB (a : Nat) : Nat → Bool
    | 0 => true
    | r + 1 =>
        let b := 8 - (r + 1)
        (if a ≤ b then goC a b 8 else true) && goB a r
  let rec goA : Nat → Bool
    | 0 => true
    | r + 1 =>
        let a := 8 - (r + 1)
        goB a 8 && goA r
  goA 8

inductive SplitTree where
  | leaf (l : Nat)
  | branch (a b : Nat) (left right : SplitTree)

def splitChild (V : Array (Array Rat)) (a b : Nat) : Array (Array Rat) :=
  let rowA := V.getD a #[]
  let rowB := V.getD b #[]
  let newRow := Array.ofFn (n := 8) fun k => (rowA.getD k.val 0 + rowB.getD k.val 0) / 2
  V.set! a newRow

def splitRoot : Array (Array Rat) :=
  Array.ofFn (n := 8) fun j => Array.ofFn (n := 8) fun k => if j.val == k.val then 1 else 0

def splitTestTree (loTable hiTable : Array Rat) (pairEnds : Array (Nat × Nat))
    (insideTable : Array (Array Bool)) (baseCosTable : Array (Array Rat))
    (netWords modelWords seedWords : Array Int)
    (massScale : Rat) (coeffScale2 : Int) (need8 : Rat) :
    SplitTree → Array (Array Rat) → Bool
  | .leaf l, V =>
      splitLeafCheck loTable hiTable pairEnds insideTable baseCosTable
        netWords modelWords seedWords massScale coeffScale2 need8 l V
  | .branch a b L R, V =>
      decide (a ≠ b) &&
        splitTestTree loTable hiTable pairEnds insideTable baseCosTable
          netWords modelWords seedWords massScale coeffScale2 need8 L (splitChild V a b) &&
        splitTestTree loTable hiTable pairEnds insideTable baseCosTable
          netWords modelWords seedWords massScale coeffScale2 need8 R (splitChild V b a)

/-! ## Part 4: B15 SixPrice Rational Kernel -/

def sixEnvBinSearch (envTable : Array Int) (targetKey : Nat) : Option Int :=
  let rec go (lo hi : Nat) (fuel : Nat) : Option Int :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
        if hi < lo then none
        else
          let mid := (lo + hi) / 2
          let x := envTable.getD mid 0
          let midKey := x.toNat / 200000
          if midKey == targetKey then some x
          else if midKey < targetKey then go (mid + 1) hi fuel
          else if mid == 0 then none
          else go lo (mid - 1) fuel
  if envTable.size == 0 then none
  else go 0 (envTable.size - 1) 30

def sixMargin (envTable : Array Int) (m a b c d e : Nat) : Int :=
  let countKey := (1 <<< (5 * a)) + (1 <<< (5 * b)) + (1 <<< (5 * c)) + (1 <<< (5 * d)) + (1 <<< (5 * e))
  let key := (m * 32 + 5) * 1073741824 + countKey
  match sixEnvBinSearch envTable key with
  | some x => x % 200000 - 100000
  | none => 1

def sixCount (l r a b c d e : Nat) : Nat :=
  (if l ≤ a && a < r then 1 else 0) +
  (if l ≤ b && b < r then 1 else 0) +
  (if l ≤ c && c < r then 1 else 0) +
  (if l ≤ d && d < r then 1 else 0) +
  (if l ≤ e && e < r then 1 else 0)

def sixDev (s : Rat) : Rat :=
  ratMax (s - 3) (4 - s)

def sixSlope (pairEnds : Array (Nat × Nat)) (w co s : Array Rat) (i : Nat) : Rat :=
  let rec go : Nat → Rat → Rat
    | 0, acc => acc
    | r + 1, acc =>
        let p := 15 - (r + 1)
        let lr := pairEnds.getD p (0, 0)
        let l := lr.1
        let ri := lr.2
        let wp := w.getD p 0
        let cp := co.getD p 0
        let sl := s.getD l 0
        let sr := s.getD ri 0
        let t1 := if i == l then wp * (sl - cp * sr) else 0
        let t2 := if i == ri then wp * (sr - cp * sl) else 0
        go r (acc + (t1 + t2))
  go 15 0

def sixLoss (pairEnds : Array (Nat × Nat)) (w co s : Array Rat) : Rat :=
  let rec go : Nat → Rat → Rat
    | 0, acc => 2 * acc
    | r + 1, acc =>
        let p := 15 - (r + 1)
        let lr := pairEnds.getD p (0, 0)
        let wp := w.getD p 0
        let cp := co.getD p 0
        let term := wp * (ratMax 0 (ratAbs cp - 1) * sixDev (s.getD lr.1 0) * sixDev (s.getD lr.2 0))
        go r (acc + term)
  go 15 0

def sixScore (loTable hiTable : Array Rat) (pairEnds : Array (Nat × Nat))
    (w co s : Array Rat) (q needVal : Rat) : Rat :=
  let rec go : Nat → Rat → Rat
    | 0, acc => acc - sixLoss pairEnds w co s + q * needVal
    | r + 1, acc =>
        let i := 6 - (r + 1)
        let h := sixSlope pairEnds w co s i
        go r (acc + ((radMinPay loTable hiTable q h + 2 * h) - h * s.getD i 0))
  go 6 0

def sixCheckBounds (s : Array Rat) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | r + 1 =>
        let i := 6 - (r + 1)
        let si := s.getD i 0
        ratLe 3 si && ratLe si 4 && go r
  go 6

def sixEvalTuple (loTable hiTable : Array Rat) (pairEnds : Array (Nat × Nat))
    (seeds chords envTable : Array Int) (coeffScale2 needVal q : Rat)
    (w : Array Rat) (m a b c d e : Nat) : Bool :=
  let rk := rank5 a b c d e
  let s := Array.ofFn (n := 6) fun j =>
    Rat.ofInt (seeds.getD (6 * (252 * m + rk) + j.val) 0) / Rat.ofInt 10000
  let co := Array.ofFn (n := 15) fun p =>
    let lr := pairEnds.getD p.val (0, 0)
    let cnt := sixCount lr.1 lr.2 a b c d e
    let ch := chords.getD (6 * (lr.2 - lr.1 - 1) + cnt) 0
    1 - Rat.ofInt ch / coeffScale2
  let marg := sixMargin envTable m a b c d e
  ratLe 0 q && sixCheckBounds s &&
    ratLe (1 + Rat.ofInt marg / Rat.ofInt 100000) (sixScore loTable hiTable pairEnds w co s q needVal)

def sixCheckTrial (loTable hiTable : Array Rat) (pairEnds : Array (Nat × Nat))
    (registry seeds chords envTable stiffWords : Array Int)
    (massScale coeffScale2 needVal : Rat) (m : Nat) : Bool :=
  let mk := (registry.getD (3 * m) 0).toNat % 37
  let q := Rat.ofInt (registry.getD (3 * m + 1) 0) / Rat.ofInt (registry.getD (3 * m + 2) 0)
  let w := Array.ofFn (n := 15) fun p =>
    Rat.ofInt (Int.ofNat (stiffWords.getD (72 * mk + 57 + p.val) 0).toNat) / massScale
  let rec goE (a b c d : Nat) : Nat → Bool
    | 0 => true
    | r + 1 =>
        let e := 6 - (r + 1)
        (if d ≤ e then
          sixEvalTuple loTable hiTable pairEnds seeds chords envTable coeffScale2 needVal q w m a b c d e
        else true) && goE a b c d r
  let rec goD (a b c : Nat) : Nat → Bool
    | 0 => true
    | r + 1 =>
        let d := 6 - (r + 1)
        (if c ≤ d then goE a b c d 6 else true) && goD a b c r
  let rec goC (a b : Nat) : Nat → Bool
    | 0 => true
    | r + 1 =>
        let c := 6 - (r + 1)
        (if b ≤ c then goD a b c 6 else true) && goC a b r
  let rec goB (a : Nat) : Nat → Bool
    | 0 => true
    | r + 1 =>
        let b := 6 - (r + 1)
        (if a ≤ b then goC a b 6 else true) && goB a r
  let rec goA : Nat → Bool
    | 0 => true
    | r + 1 =>
        let a := 6 - (r + 1)
        goB a 6 && goA r
  goA 6

def sixPriceCheckAll (loTable hiTable : Array Rat) (pairEnds : Array (Nat × Nat))
    (registry seeds chords envTable stiffWords : Array Int)
    (massScale coeffScale2 needVal : Rat) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | r + 1 =>
        let m := 37 - (r + 1)
        sixCheckTrial loTable hiTable pairEnds registry seeds chords envTable stiffWords
          massScale coeffScale2 needVal m && go r
  go 37

end DiskCovering.N24.Lower.NativeKernel

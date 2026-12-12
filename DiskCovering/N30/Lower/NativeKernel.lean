module

@[expose] public section

/-!
Pure `Init`-only computational kernel for the N30 array coverage checker.
Placed in its own precompiled `[[lean_lib]]` (`N30Native`) with zero
`DiskCovering` or `Mathlib` dependencies so Lake compiles only this module
to a native shared library across macOS, Linux, and Windows.
-/

namespace DiskCovering.N30.Lower.NativeKernel

namespace TenDisk

structure Span where
  lo : Int
  hi : Int

def singleton (v : Int) : Span := ⟨v, v⟩

def gap (a b : Span) : Int := max 0 (max (a.lo - b.hi) (b.lo - a.hi))

def magnitude (a : Span) : Int := max (max a.lo (-a.lo)) (max a.hi (-a.hi))

structure Box where
  x : Span
  y : Span

def distanceFloor (a b : Box) : Int := (gap a.x b.x) ^ 2 + (gap a.y b.y) ^ 2

def normCeiling (a : Box) : Int := (magnitude a.x) ^ 2 + (magnitude a.y) ^ 2

def Span.lower (s : Span) : Span := ⟨s.lo, (s.lo + s.hi) / 2⟩
def Span.upper (s : Span) : Span := ⟨(s.lo + s.hi) / 2, s.hi⟩

def Box.splitX (b : Box) : Bool := decide (b.y.hi - b.y.lo ≤ b.x.hi - b.x.lo)
def Box.left (b : Box) : Box := if b.splitX then ⟨b.x.lower, b.y⟩ else ⟨b.x, b.y.lower⟩
def Box.right (b : Box) : Box := if b.splitX then ⟨b.x.upper, b.y⟩ else ⟨b.x, b.y.upper⟩

end TenDisk

namespace IntegerBounds

open DiskCovering.N30.Lower.NativeKernel.TenDisk

@[inline] def max64 (a b : Int64) : Int64 := if a < b then b else a

structure Packed where
  xl : Int64
  xh : Int64
  yl : Int64
  yh : Int64

@[inline] def pack (b : Box) : Packed :=
  ⟨b.x.lo.toInt64, b.x.hi.toInt64, b.y.lo.toInt64, b.y.hi.toInt64⟩

@[inline] def packedHits (a b : Packed) : Bool :=
  let x := max64 0 (max64 (a.xl - b.xh) (b.xl - a.xh))
  let y := max64 0 (max64 (a.yl - b.yh) (b.yl - a.yh))
  x * x + y * y ≤ 100000000

@[inline] def packedContains (a b : Packed) : Bool :=
  let x := max64 (a.xh - b.xl) (b.xh - a.xl)
  let y := max64 (a.yh - b.yl) (b.yh - a.yl)
  x * x + y * y ≤ 100000000

end IntegerBounds

namespace ArrayCoverage

open DiskCovering.N30.Lower.NativeKernel.TenDisk DiskCovering.N30.Lower.NativeKernel.IntegerBounds

structure Instruction where
  bounds : Packed
  quantity : Nat
  skipped : Nat

/-- An instruction can jump across its complete subtree after one integer test. -/
def scanAt (code : Array Instruction) (b : Packed) (fuel pc total : Nat) : Nat :=
  match fuel with
  | 0 => total
  | k + 1 =>
    if h : pc < code.size then
      let item := code[pc]
      if !packedHits item.bounds b then
        scanAt code b (k - item.skipped) (pc + 1 + item.skipped) total
      else if item.skipped == 0 || packedContains item.bounds b then
        scanAt code b (k - item.skipped) (pc + 1 + item.skipped) (total + item.quantity)
      else
        scanAt code b k (pc + 1) total
    else total
termination_by fuel

@[noinline] def verify (code : Array Instruction) (threshold : Int) (limit : Nat) :
    Nat → Box → Bool
  | fuel, b =>
    if normCeiling b < threshold ^ 2 then true
    else if scanAt code (pack b) code.size 0 0 ≤ limit then true
    else match fuel with
      | 0 => false
      | k + 1 => verify code threshold limit k b.left && verify code threshold limit k b.right

end ArrayCoverage

namespace NativeSchur

abbrev Table := Array (Array Int)

@[inline] def getAt (t : Table) (i j : Nat) : Int :=
  (t.getD i #[]).getD j 0

@[inline] def setAt (t : Table) (i j : Nat) (v : Int) : Table :=
  if hi : i < t.size then
    let row := t[i]
    if hj : j < row.size then
      let t' := t.set i #[]
      t'.set i (row.set j v) (by simp [t', hi])
    else t
  else t

def collectActive (ak bk : Array Int) (k : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | j + 1, acc =>
    if k < j then
      if ak.getD j 0 != 0 || bk.getD j 0 != 0 then
        collectActive ak bk k j (j :: acc)
      else
        collectActive ak bk k j acc
    else acc

def updateRow (ak bk : Array Int) (p : Int) (i : Nat) (aki bki : Int) :
    List Nat → Table × Table → Table × Table
  | [], st => st
  | j :: rest, (A, B) =>
    let akj := ak.getD j 0
    let bkj := bk.getD j 0
    let da := (aki * akj + bki * bkj) / p
    let db := (aki * bkj - bki * akj) / p
    let aij := getAt A i j - da
    let bij := getAt B i j - db
    let A1 := setAt A i j aij
    let A2 := setAt A1 j i aij
    let B1 := setAt B i j bij
    let B2 := setAt B1 j i (-bij)
    updateRow ak bk p i aki bki rest (A2, B2)

def updateAll (ak bk : Array Int) (p diagShift : Int) :
    List Nat → Table × Table → Table × Table
  | [], st => st
  | i :: rest, (A, B) =>
    let aki := ak.getD i 0
    let bki := bk.getD i 0
    let aii := getAt A i i - (aki * aki + bki * bki + p - 1) / p - diagShift
    let A1 := setAt A i i aii
    updateAll ak bk p diagShift rest (updateRow ak bk p i aki bki rest (A1, B))

@[noinline] def runSchur (n k : Nat) (st : Table × Table) : Bool :=
  if k < n then
    match st with
    | (A, B) =>
      let ak := A.getD k #[]
      let bk := B.getD k #[]
      let p := ak.getD k 0
      if p == 0 then
        if (collectActive ak bk k n []).isEmpty then
          runSchur n (k + 1) (A, B)
        else false
      else if 0 < p then
        let act := collectActive ak bk k n []
        let diagShift : Int := 2 * Int.ofNat (act.length - 1)
        runSchur n (k + 1) (updateAll ak bk p diagShift act (A, B))
      else false
  else true
termination_by n - k

end NativeSchur

namespace NativeNet

def unitX : Array Int :=
  #[1000000, 923880, 707107, 382683, 0, -382683, -707107, -923880,
    -1000000, -923880, -707107, -382683, 0, 382683, 707107, 923880]

def unitY : Array Int :=
  #[0, 382683, 707107, 923880, 1000000, 923880, 707107, 382683,
    0, -382683, -707107, -923880, -1000000, -923880, -707107, -382683]

def highCos : Array Int :=
  #[39258, 86285, 133120, 179659, 225800, 271439, 316475, 360809,
    404342, 446977, 488620, 529178, 568560, 606681, 643454, 678799]

def lowCos : Array Int :=
  #[678799, 643454, 606681, 568560, 529178, 488620, 446977, 404342,
    360809, 316475, 271439, 225800, 179659, 133120, 86285, 39258]

def cappedCosts : Array Int :=
  #[39258, 54949, 70625, 86285, 101923, 117536, 133120, 148671,
    164185, 179659, 195089, 210470, 225800, 241074, 256288, 271439,
    286523, 301536, 316475, 331336, 346116, 360809, 375414, 389926,
    404342, 418658, 432871, 446977, 460973, 474855, 488620, 502264,
    515784, 529178, 542440, 555569, 568560, 581412, 594120, 606681,
    619092, 631351, 643454, 655399, 667181, 678799]

@[inline] def absInt (x : Int) : Int := if x < 0 then -x else x

def accumEdges (E : Fin 152 → Fin 85 × Fin 85) (v : Array Int) (e : Nat)
    (sumCap : Int) (nx ny : Array Int) : Int × Array Int × Array Int :=
  if h : e < 152 then
    let fx := v.getD (2 * e) 0
    let fy := v.getD (2 * e + 1) 0
    let rc : Int := Int.ofNat (Nat.sqrt (fx * fx + fy * fy).natAbs) + 1
    let ep := E ⟨e, h⟩
    let u := ep.1.val
    let w := ep.2.val
    let nx1 := nx.setIfInBounds u (nx.getD u 0 + fx)
    let nx2 := nx1.setIfInBounds w (nx1.getD w 0 - fx)
    let ny1 := ny.setIfInBounds u (ny.getD u 0 + fy)
    let ny2 := ny1.setIfInBounds w (ny1.getD w 0 - fy)
    accumEdges E v (e + 1) (sumCap + rc) nx2 ny2
  else (sumCap, nx, ny)
termination_by 152 - e

def checkInteriorZero (nx ny : Array Int) (i : Nat) : Bool :=
  if i < 85 then
    if nx.getD i 0 == 0 && ny.getD i 0 == 0 then
      checkInteriorZero nx ny (i + 1)
    else false
  else true
termination_by 85 - i

def accumPins (v nx ny : Array Int) (i : Nat) (sumLoss : Int) : Option Int :=
  if i < 16 then
    let at_ := v.getD (304 + 2 * i) 0
    let af := v.getD (304 + 2 * i + 1) 0
    if 0 ≤ at_ ∧ 0 ≤ af then
      let st := (i + 3) % 16
      let sf := (i + 13) % 16
      let ex := absInt (1000000 * nx.getD i 0 - at_ * unitX.getD st 0 - af * unitX.getD sf 0)
      let ey := absInt (1000000 * ny.getD i 0 - at_ * unitY.getD st 0 - af * unitY.getD sf 0)
      accumPins v nx ny (i + 1) (sumLoss + (ex + ey + 2 * (at_ + af)))
    else none
  else some sumLoss
termination_by 16 - i

def creditSum (v : Array Int) (j i : Nat) (acc : Int) : Int :=
  if i < 16 then
    let d := (i + 31 - j) % 16
    let at_ := v.getD (304 + 2 * i) 0
    let af := v.getD (304 + 2 * i + 1) 0
    creditSum v j (i + 1) (acc + (at_ * highCos.getD d 0 + af * lowCos.getD d 0))
  else acc
termination_by 16 - i

def checkAcceptLoops (v : Array Int) (lhs : Int) (j : Nat) : Bool :=
  if j < 16 then
    if lhs ≤ 1000000000 * creditSum v j 0 0 then
      checkAcceptLoops v lhs (j + 1)
    else false
  else true
termination_by 16 - j

def cappedSum (v : Array Int) (j k i : Nat) (acc : Int) : Int :=
  if i < 16 then
    let d1 := (i + 31 - j) % 16
    let d2 := (i + 31 - k) % 16
    let col := 2 * d1 + d2
    let at_ := v.getD (304 + 2 * i) 0
    let af := v.getD (304 + 2 * i + 1) 0
    cappedSum v j k (i + 1) (acc + (at_ * cappedCosts.getD col 0 + af * cappedCosts.getD (45 - col) 0))
  else acc
termination_by 16 - i

def checkCappedInner (v : Array Int) (lhs : Int) (j k : Nat) : Bool :=
  if k < 16 then
    if j == k then
      checkCappedInner v lhs j (k + 1)
    else if lhs ≤ 1000000000 * cappedSum v j k 0 0 then
      checkCappedInner v lhs j (k + 1)
    else false
  else true
termination_by 16 - k

def checkCappedOuter (v : Array Int) (lhs : Int) (j : Nat) : Bool :=
  if j < 16 then
    if checkCappedInner v lhs j 0 then
      checkCappedOuter v lhs (j + 1)
    else false
  else true
termination_by 16 - j

def checkCore (E : Fin 152 → Fin 85 × Fin 85) (v : Array Int) : Option Int :=
  let (sumCap, nx, ny) := accumEdges E v 0 0 (Array.replicate 85 0) (Array.replicate 85 0)
  if checkInteriorZero nx ny 16 then
    match accumPins v nx ny 0 0 with
    | some sumLoss => some (218039432 * 1000000 * sumCap + 1000000000 * sumLoss + 1)
    | none => none
  else none

@[noinline] def checkAccept (E : Fin 152 → Fin 85 × Fin 85) (v : Array Int) : Bool :=
  match checkCore E v with
  | some lhs => checkAcceptLoops v lhs 0
  | none => false

@[noinline] def checkCappedAccept (E : Fin 152 → Fin 85 × Fin 85) (v : Array Int) : Bool :=
  match checkCore E v with
  | some lhs => checkCappedOuter v lhs 0
  | none => false

end NativeNet

end DiskCovering.N30.Lower.NativeKernel

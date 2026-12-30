module

@[expose] public section

namespace DiskCovering.Energy.Schur.HermitianSchurNative


/-- Collect strictly increasing active indices `j ∈ [pos, n)` with `rowAk[j] ≠ 0 ∨ rowBk[j] ≠ 0`. -/
def collectActive (rowAk rowBk : Array Int) (n : Nat) (pos : Nat) (acc : Array Nat) : Array Nat :=
  if pos < n then
    let acc' :=
      if rowAk.getD pos 0 != 0 || rowBk.getD pos 0 != 0 then acc.push pos else acc
    collectActive rowAk rowBk n (pos + 1) acc'
  else acc
termination_by n - pos

/-- Update row `i` (`rowAi, rowBi`) at columns `active[v]` for `v ∈ [vStart, active.size)`. -/
def updateRowOffDiag (rowAk rowBk : Array Int) (active : Array Nat)
    (aki bki p : Int) (v : Nat) (rowAi rowBi : Array Int) : Array Int × Array Int :=
  if hv : v < active.size then
    let j := active[v]
    let akj := rowAk.getD j 0
    let bkj := rowBk.getD j 0
    let newA := rowAi.getD j 0 - (aki * akj + bki * bkj) / p
    let newB := rowBi.getD j 0 - (aki * bkj - bki * akj) / p
    updateRowOffDiag rowAk rowBk active aki bki p (v + 1)
      (rowAi.set! j newA) (rowBi.set! j newB)
  else (rowAi, rowBi)
termination_by active.size - v

/-- Sparse upper-triangular Schur elimination for all active rows `u ∈ [uStart, active.size)`. -/
def updateActiveRows (rowAk rowBk : Array Int) (active : Array Nat)
    (p diagPen : Int) (u : Nat) (A B : Array (Array Int)) :
    Array (Array Int) × Array (Array Int) :=
  if hu : u < active.size then
    let i := active[u]
    let aki := rowAk.getD i 0
    let bki := rowBk.getD i 0
    let rowAi := A.getD i #[]
    let rowBi := B.getD i #[]
    let A := A.set! i #[]
    let B := B.set! i #[]
    let diagNew := rowAi.getD i 0 - (aki * aki + bki * bki + p - 1) / p - diagPen
    let rowAi := rowAi.set! i diagNew
    let rowBi := rowBi.set! i 0
    let (rowAi, rowBi) := updateRowOffDiag rowAk rowBk active aki bki p (u + 1) rowAi rowBi
    updateActiveRows rowAk rowBk active p diagPen (u + 1) (A.set! i rowAi) (B.set! i rowBi)
  else (A, B)
termination_by active.size - u

/-- Compiled exact mirror of `DiskCovering.Energy.Schur.Exact.HermitianSchur.runSchur` using
    sparse upper-triangular in-place updates. -/
@[noinline] def runSchur (n k : Nat) (A B : Array (Array Int)) : Bool :=
  if k < n then
    let rowAk := A.getD k #[]
    let rowBk := B.getD k #[]
    let p := rowAk.getD k 0
    if p == 0 then
      let active := collectActive rowAk rowBk n (k + 1) #[]
      if active.size == 0 then runSchur n (k + 1) A B else false
    else if 0 < p then
      let active := collectActive rowAk rowBk n (k + 1) #[]
      let cnt := active.size
      if cnt == 0 then
        runSchur n (k + 1) A B
      else
        let diagPen : Int := 2 * Int.ofNat (cnt - 1)
        let (A', B') := updateActiveRows rowAk rowBk active p diagPen 0 A B
        runSchur n (k + 1) A' B'
    else false
  else true
termination_by n - k

/-- In-place entry addition on an `n × n` integer table. -/
@[inline] def hAddFast (t : Array (Array Int)) (a b : Nat) (v : Int) : Array (Array Int) :=
  if ha : a < t.size then
    let row := t[a]
    if hb : b < row.size then
      let t' := t.set a #[]
      let row' := row.set b (row[b] + v)
      t'.set! a row'
    else t
  else t

/-- Compiled exact mirror of `DiskCovering.Energy.Schur.Exact.HermitianSchur.buildTablesAux` taking
    flattened `(num, den, tag, a, b)` tuples (`tag`: 0=norm, 1=rod, 2=cross). -/
def buildTablesAux (M : Nat) :
    List (Int × Nat × Nat × Nat × Nat) → Array (Array Int) × Array (Array Int) →
    Array (Array Int) × Array (Array Int)
  | [], st => st
  | (num, den, tag, a, b) :: rest, (A, B) =>
    let h : Int := num * Int.ofNat (M / den)
    if tag == 0 then
      buildTablesAux M rest (hAddFast A a a (2 * h), B)
    else if tag == 1 then
      let A1 := hAddFast A a a (2 * h)
      let A2 := hAddFast A1 b b (2 * h)
      let A3 := hAddFast A2 a b (-(2 * h))
      let A4 := hAddFast A3 b a (-(2 * h))
      buildTablesAux M rest (A4, B)
    else
      let B1 := hAddFast B a b h
      let B2 := hAddFast B1 b a (-h)
      buildTablesAux M rest (A, B2)

def commonDen : List (Int × Nat × Nat × Nat × Nat) → Nat
  | [] => 1
  | (_, den, _, _, _) :: rest => Nat.lcm den (commonDen rest)

/-- Compiled exact mirror of `DiskCovering.Energy.Schur.Exact.HermitianSchur.check`. -/
@[noinline] def checkTerms (n : Nat) (ts : List (Int × Nat × Nat × Nat × Nat)) : Bool :=
  let M := commonDen ts * (2 ^ 32)
  let zero := Array.replicate n (Array.replicate n (0 : Int))
  let (A, B) := buildTablesAux M ts (zero, zero)
  runSchur n 0 A B


/-- Check symmetry of row `i` for columns `[j, n)`. -/
def checkSymRow (n : Nat) (A : Array (Array Int)) (i j : Nat) : Bool :=
  if j < n then
    if (A.getD i #[]).getD j 0 == (A.getD j #[]).getD i 0 then
      checkSymRow n A i (j + 1)
    else false
  else true
termination_by n - j

/-- Check symmetry of an integer table for rows `[i, n)`. -/
def checkSymFrom (n : Nat) (A : Array (Array Int)) (i : Nat) : Bool :=
  if i < n then
    if checkSymRow n A i (i + 1) then checkSymFrom n A (i + 1) else false
  else true
termination_by n - i

/-- Check symmetry of an integer table of dimension `n`. -/
def checkSymRows (n : Nat) (A : Array (Array Int)) : Bool :=
  checkSymFrom n A 0

/-- Native pure-`Init` sparse Schur check for a symmetric integer table. -/
@[noinline] def checkSymmetricTable (n : Nat) (A : Array (Array Int)) : Bool :=
  let zero := Array.replicate n (Array.replicate n (0 : Int))
  checkSymRows n A && runSchur n 0 A zero

end DiskCovering.Energy.Schur.HermitianSchurNative

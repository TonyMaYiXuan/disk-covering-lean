module

public import DiskCovering.N13.Root.Input
public import DiskCovering.Exact.Certificate.FinsetCheck

@[expose] public section

namespace DiskCovering.N13.Root

open scoped BigOperators Matrix

abbrev Index := Fin 119
abbrev Square (K : Type*) := Matrix Index Index K

def row (i : Index) := equations.getD i.val []

def midpointQ (i : Index) : ℚ := ((midpointDigits.getD i.val 0 : ℤ) : ℚ) / midpointScale

/-- A proposed integer inverse at the fixed scale, against the specified
119 equations, midpoint, and box. All inverse entries are untrusted. -/
structure Certificate where
  inverseEntries : Array Int

def certificate : Certificate := ⟨inverseDigits⟩

def inverseTable (c : Certificate) : Array (Array ℚ) :=
  Array.ofFn fun i : Index => Array.ofFn fun j : Index =>
    ((c.inverseEntries.getD (119*i.val+j.val) 0 : ℤ) : ℚ) / inverseScale

def fromTable (t : Array (Array ℚ)) : Square ℚ :=
  fun i j => (t.getD i.val #[]).getD j.val 0

def inverseQ : Square ℚ := fromTable (inverseTable certificate)

def jacTable : Array (Array ℚ) :=
  Array.ofFn fun i : Index => Array.ofFn fun j : Index => rowPartial (row i) midpointQ j

def jacQ : Square ℚ := fromTable jacTable

theorem jacQ_eq (i j : Index) : jacQ i j = rowPartial (row i) midpointQ j := by
  simp [jacQ, jacTable, fromTable, Array.getD, i.isLt, j.isLt]

def seedTable : Array ℚ := Array.ofFn fun i : Index => rowEval (row i) midpointQ

def seedQ (i : Index) : ℚ := seedTable.getD i.val 0

theorem seedQ_eq (i : Index) : seedQ i = rowEval (row i) midpointQ := by
  simp [seedQ, seedTable, Array.getD, i.isLt]

def residualRow (a b : Square ℚ) (i : Index) : ℚ := ∑ j, |(1-a*b) i j|

/-- Materialized supports of the sparse Jacobian. Left multiplication uses
its columns, right multiplication uses its rows. -/
def rowSupports : Array (Finset Index) :=
  Array.ofFn fun i : Index => Finset.univ.filter (fun j => jacQ i j ≠ 0)

def columnSupports : Array (Finset Index) :=
  Array.ofFn fun j : Index => Finset.univ.filter (fun i => jacQ i j ≠ 0)

def leftProduct (a : Square ℚ) (i j : Index) : ℚ :=
  ∑ k ∈ columnSupports.getD j.val ∅, a i k * jacQ k j

def rightProduct (a : Square ℚ) (i j : Index) : ℚ :=
  ∑ k ∈ rowSupports.getD i.val ∅, jacQ i k * a k j

theorem leftProduct_eq (a : Square ℚ) (i j : Index) : leftProduct a i j = (a*jacQ) i j := by
  have hcol : columnSupports.getD j.val ∅ = Finset.univ.filter (fun k => jacQ k j ≠ 0) := by
    simp [columnSupports, Array.getD, j.isLt]
  rw [leftProduct, hcol, Finset.sum_filter, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : jacQ k j = 0 <;> simp [h]

theorem rightProduct_eq (a : Square ℚ) (i j : Index) : rightProduct a i j = (jacQ*a) i j := by
  have hrow : rowSupports.getD i.val ∅ = Finset.univ.filter (fun k => jacQ i k ≠ 0) := by
    simp [rowSupports, Array.getD, i.isLt]
  rw [rightProduct, hrow, Finset.sum_filter, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : jacQ i k = 0 <;> simp [h]

def leftResidual (a : Square ℚ) (i : Index) : ℚ :=
  ∑ j, |(if i = j then 1 else 0) - leftProduct a i j|

def rightResidual (a : Square ℚ) (i : Index) : ℚ :=
  ∑ j, |(if i = j then 1 else 0) - rightProduct a i j|

theorem leftResidual_eq (a : Square ℚ) (i : Index) : leftResidual a i = residualRow a jacQ i := by
  simp only [leftResidual, residualRow, Matrix.sub_apply, Matrix.one_apply, leftProduct_eq]

theorem rightResidual_eq (a : Square ℚ) (i : Index) : rightResidual a i = residualRow jacQ a i := by
  simp only [rightResidual, residualRow, Matrix.sub_apply, Matrix.one_apply, rightProduct_eq]

def checkRow (a : Square ℚ) (i : Index) : Bool :=
  decide (leftResidual a i ≤ 1/4 ∧ rightResidual a i ≤ 1/4 ∧
    (∑ j, |a i j|) ≤ 400 ∧ |(a *ᵥ seedQ) i| ≤ boxWidth/2 ∧
    rowWeight (row i) ≤ 1000)

def check (c : Certificate) : Bool :=
  let a := fromTable (inverseTable c)
  (Finset.univ : Finset Index).checkAll (checkRow a) &&
    decide (equations.size = 119 ∧ midpointDigits.size = 119 ∧ c.inverseEntries.size = 119*119)

theorem checked_row (c : Certificate) (h : check c = true) (i : Index) :
    let a := fromTable (inverseTable c)
    residualRow a jacQ i ≤ 1/4 ∧ residualRow jacQ a i ≤ 1/4 ∧
    (∑ j, |a i j|) ≤ 400 ∧ |(a *ᵥ seedQ) i| ≤ boxWidth/2 ∧
    rowWeight (row i) ≤ 1000 := by
  unfold check at h
  have hi := (Finset.checkAll_eq_true _ _).mp (Bool.and_eq_true_iff.mp h).1 i (Finset.mem_univ i)
  unfold checkRow at hi
  simpa only [leftResidual_eq, rightResidual_eq] using of_decide_eq_true hi

theorem row_checked (h : check certificate = true) (i : Index) :
    residualRow inverseQ jacQ i ≤ 1/4 ∧ residualRow jacQ inverseQ i ≤ 1/4 ∧
    (∑ j, |inverseQ i j|) ≤ 400 ∧ |(inverseQ *ᵥ seedQ) i| ≤ boxWidth/2 ∧
    rowWeight (row i) ≤ 1000 := checked_row certificate h i

end DiskCovering.N13.Root

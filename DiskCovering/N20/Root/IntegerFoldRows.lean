module

public import DiskCovering.N20.Root.IntegerLogicalRows
public import DiskCovering.N20.Root.IntegerSparse

@[expose] public section

/-! The actual shared arrays and sparse fold compute the logical integer rows. -/
namespace DiskCovering.N20.Root.IntegerRuntime

open scoped BigOperators
open IntegerArithmetic

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem getD_ofFn {α : Type} (f : Fin 198 → α) (i : Fin 198) (d : α) :
    (Array.ofFn f).getD i.val d = f i := by
  simp [Array.getD_eq_getD_getElem?, i.isLt]

private theorem fold_sum {α : Type} (xs : List α) (f : α → ℤ) :
    xs.foldl (fun a i => a + f i) 0 = (xs.map f).sum := by
  have h (a : ℤ) : xs.foldl (fun b i => b + f i) a = a + (xs.map f).sum := by
    induction xs generalizing a with
    | nil => simp
    | cons i rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      ring
  simpa using h 0

private theorem finRange_sum (f : Fin 198 → ℤ) :
    (List.finRange 198).foldl (fun a i => a + f i) 0 = ∑ i, f i := by
  rw [fold_sum]
  rw [← List.sum_toFinset _ (List.nodup_finRange 198), List.toFinset_finRange]

@[simp] theorem prepare_row (i : Fin 198) :
    prepare.rows.getD i.val zeroPolynomial = PolynomialData.polynomials i := by
  simp only [prepare, getD_ofFn]

@[simp] theorem prepare_center (i : Fin 198) :
    prepare.center.getD i.val 0 = centerInt i := rfl

@[simp] theorem prepare_inverse (i j : Fin 198) :
    (prepare.inverse.getD i.val #[]).getD j.val 0 = inverseInt i j := by
  simp only [prepare, inverseInt]

@[simp] theorem prepare_value (i : Fin 198) :
    prepare.values.getD i.val 0 = valueInt i := by
  simp only [prepare, getD_ofFn, valueInt]
  rfl

@[simp] theorem prepare_mass (i : Fin 198) :
    prepare.masses.getD i.val 0 = massInt i := by
  simp only [prepare, getD_ofFn, massInt]

def jacRow (i : Fin 198) : Array ℤ :=
  derivativeFolds (Array.replicate 198 0)
    ((List.finRange 198).map fun k => (PolynomialData.polynomials k, inverseInt i k))
    centerInt qx

theorem jacRow_read (i j : Fin 198) :
    (jacRow i).getD j.val 0 =
      ∑ k : Fin 198, inverseInt i k * partialInt k j := by
  have hj : j.val < (Array.replicate 198 (0 : ℤ)).size := by simp
  unfold jacRow
  rw [derivativeFolds_read _ _ _ _ _ hj]
  simp only [List.map_map, Function.comp_def, partialInt]
  rw [← List.sum_toFinset _ (List.nodup_finRange 198), List.toFinset_finRange]
  simp [Array.getD_eq_getD_getElem?, j.isLt]

private theorem prepare_jacRow (i : Fin 198) :
    (let y := prepare.inverse.getD i.val #[]
     let x := fun j : Fin 198 => prepare.center.getD j.val 0
     (List.finRange 198).foldl (fun a k =>
       Exact.Matrix.SparseAccum.sparseFold a
         (derivativeTerms (prepare.rows.getD k.val zeroPolynomial) x qx (y.getD k.val 0)))
       (Array.replicate 198 0)) = jacRow i := by
  simp only [jacRow, derivativeFolds, List.foldl_map,
    prepare_row, prepare_center, prepare_inverse]

theorem components_eq (i : Fin 198) :
    prepare.components i = (errorInt i, residualInt i, curvatureInt i) := by
  simp only [Prepared.components]
  rw [prepare_jacRow]
  simp only [prepare_inverse, prepare_value,
    prepare_mass, finRange_sum, jacRow_read, errorInt, residualInt, curvatureInt]

end DiskCovering.N20.Root.IntegerRuntime

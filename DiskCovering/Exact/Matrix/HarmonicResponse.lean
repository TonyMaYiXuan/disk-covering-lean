module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic

@[expose] public section

/-! Exact perturbation estimates for a finite Dirichlet system.

The matrix norm in this file is the maximum absolute row sum, including for
rectangular response matrices. No assertion about a numerical residual is
used as an equality. The conclusions concern the inverse and response of the
*true* matrix, not the rational proposal. -/

namespace DiskCovering.Exact.Matrix.HarmonicResponse
open scoped BigOperators _root_.Matrix
open _root_.Matrix

attribute [local instance] Matrix.linftyOpNormedAddCommGroup
attribute [local instance] Matrix.linftyOpNormedRing

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]

noncomputable def rowNorm (A : Matrix m n ℝ) : ℝ := ‖A‖

theorem rowNorm_nonneg (A : Matrix m n ℝ) : 0 ≤ rowNorm A := norm_nonneg _

theorem rowNorm_add (A B : Matrix m n ℝ) :
    rowNorm (A + B) ≤ rowNorm A + rowNorm B := norm_add_le _ _

theorem rowNorm_mul (A : Matrix m n ℝ) (B : Matrix n k ℝ) :
    rowNorm (A * B) ≤ rowNorm A * rowNorm B := Matrix.linfty_opNorm_mul _ _

theorem row_sum_le (A : Matrix m n ℝ) (i : m) :
    ∑ j, |A i j| ≤ rowNorm A := by
  rw [rowNorm, Matrix.linfty_opNorm_def]
  have h := Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ i)
  simpa only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using
    (NNReal.coe_le_coe.mpr h)

theorem rowNorm_le (A : Matrix m n ℝ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, ∑ j, |A i j| ≤ b) : rowNorm A ≤ b := by
  rw [rowNorm, Matrix.linfty_opNorm_def]
  have h' : ∀ i ∈ (Finset.univ : Finset m), (∑ j, ‖A i j‖₊) ≤ (⟨b, hb⟩ : NNReal) := by
    intro i _
    apply NNReal.coe_le_coe.mp
    change ((∑ j, ‖A i j‖₊ : NNReal) : ℝ) ≤ b
    simpa only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using h i
  exact Finset.sup_le h'

theorem entry_abs_le (A : Matrix m n ℝ) (i : m) (j : n) :
    |A i j| ≤ rowNorm A := by
  exact (Finset.single_le_sum (fun j _ => abs_nonneg (A i j))
    (Finset.mem_univ j)).trans (row_sum_le A i)

variable [DecidableEq n]

/-- A contraction defect proves invertibility in finite dimension. -/
theorem isUnit_of_inverse_residual (A Y : Matrix n n ℝ)
    {η : ℝ} (hres : rowNorm (1 - Y * A) ≤ η) (hη : η < 1) : IsUnit A := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x z hxz
  have hzero : A *ᵥ (x - z) = 0 := by rw [Matrix.mulVec_sub, hxz, sub_self]
  have hfixed : (1 - Y * A) *ᵥ (x - z) = x - z := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hzero]
    simp
  have hnorm := Matrix.linfty_opNorm_mulVec (1 - Y * A) (x - z)
  rw [hfixed] at hnorm
  have hbound : ‖x - z‖ ≤ η * ‖x - z‖ :=
    hnorm.trans (mul_le_mul_of_nonneg_right hres (norm_nonneg _))
  have hz : ‖x - z‖ = 0 := by nlinarith [norm_nonneg (x - z)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-- The approximate inverse gives an explicit bound on the actual inverse. -/
theorem inverse_bound (A Y : Matrix n n ℝ) {η y : ℝ}
    (hres : rowNorm (1 - Y * A) ≤ η) (hη : η < 1)
    (hY : rowNorm Y ≤ y) :
    IsUnit A ∧ rowNorm A⁻¹ ≤ y / (1 - η) := by
  have hA := isUnit_of_inverse_residual A Y hres hη
  refine ⟨hA, (le_div_iff₀ (by linarith : 0 < 1 - η)).mpr ?_⟩
  have hid : A⁻¹ = Y + (1 - Y * A) * A⁻¹ := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA)]
    simp
  have hbound : rowNorm A⁻¹ ≤ y + η * rowNorm A⁻¹ := by
    calc
      rowNorm A⁻¹ = rowNorm (Y + (1 - Y * A) * A⁻¹) := congrArg rowNorm hid
      _ ≤ rowNorm Y + rowNorm ((1 - Y * A) * A⁻¹) := rowNorm_add _ _
      _ ≤ y + rowNorm (1 - Y * A) * rowNorm A⁻¹ := add_le_add hY (rowNorm_mul _ _)
      _ ≤ y + η * rowNorm A⁻¹ := add_le_add_right
        (mul_le_mul_of_nonneg_right hres (rowNorm_nonneg _)) _
  nlinarith

/-- Transfer the proposal's inverse residual to the true Dirichlet matrix. -/
theorem perturbed_inverse_residual (A Abar Y : Matrix n n ℝ)
    {res y δ : ℝ} (hres : rowNorm (1 - Y * Abar) ≤ res)
    (hY : rowNorm Y ≤ y) (hδ : rowNorm (A - Abar) ≤ δ) :
    rowNorm (1 - Y * A) ≤ res + y * δ := by
  have hid : 1 - Y * A = (1 - Y * Abar) + -(Y * (A - Abar)) := by
    rw [Matrix.mul_sub]
    abel
  rw [hid]
  calc
    _ ≤ rowNorm (1 - Y * Abar) + rowNorm (-(Y * (A - Abar))) := rowNorm_add _ _
    _ = rowNorm (1 - Y * Abar) + rowNorm (Y * (A - Abar)) := by simp [rowNorm]
    _ ≤ res + rowNorm Y * rowNorm (A - Abar) := add_le_add hres (rowNorm_mul _ _)
    _ ≤ res + y * δ := add_le_add_right
      (mul_le_mul hY hδ (rowNorm_nonneg _) ((rowNorm_nonneg _).trans hY)) _

/-- The exact response of `A T + F = 0`. -/
noncomputable def response (A : Matrix n n ℝ) (F : Matrix n k ℝ) : Matrix n k ℝ :=
  -(A⁻¹ * F)

omit [Fintype k] in
theorem response_equation (A : Matrix n n ℝ) (F : Matrix n k ℝ) (hA : IsUnit A) :
    A * response A F + F = 0 := by
  simp [response, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA)]

/-- Residuals and perturbations bound the *row sum* response error; this is
stronger than merely bounding each entry. -/
theorem response_error (A Abar Y : Matrix n n ℝ) (F Fbar Tbar : Matrix n k ℝ)
    {η y δA δF res ε : ℝ}
    (hres : rowNorm (1 - Y * A) ≤ η) (hη : η < 1)
    (hY : rowNorm Y ≤ y)
    (hδA : rowNorm (A - Abar) ≤ δA) (hδF : rowNorm (F - Fbar) ≤ δF)
    (hresT : rowNorm (Abar * Tbar + Fbar) ≤ res)
    (hbudget : y / (1 - η) * (res + δA * rowNorm Tbar + δF) ≤ ε) :
    IsUnit A ∧ rowNorm (response A F - Tbar) ≤ ε := by
  obtain ⟨hA, hinv⟩ := inverse_bound A Y hres hη hY
  refine ⟨hA, le_trans ?_ hbudget⟩
  have hid : response A F - Tbar = -(A⁻¹ * (A * Tbar + F)) := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA), Matrix.one_mul]
    simp [response]
    abel
  have hdecomp : A * Tbar + F = (Abar * Tbar + Fbar) +
      ((A - Abar) * Tbar + (F - Fbar)) := by
    rw [Matrix.sub_mul]
    abel
  have hr : rowNorm (A * Tbar + F) ≤ res + δA * rowNorm Tbar + δF := by
    rw [hdecomp]
    calc
      _ ≤ rowNorm (Abar * Tbar + Fbar) +
          (rowNorm ((A - Abar) * Tbar) + rowNorm (F - Fbar)) :=
        (rowNorm_add _ _).trans (add_le_add_right (rowNorm_add _ _) _)
      _ ≤ res + (δA * rowNorm Tbar + δF) := add_le_add hresT
        (add_le_add ((rowNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right hδA (rowNorm_nonneg _))) hδF)
      _ = _ := by ring
  rw [hid]
  simp only [rowNorm, norm_neg]
  exact (rowNorm_mul _ _).trans
    (mul_le_mul hinv hr (rowNorm_nonneg _) ((rowNorm_nonneg _).trans hinv))

end DiskCovering.Exact.Matrix.HarmonicResponse

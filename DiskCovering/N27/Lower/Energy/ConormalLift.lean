module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic

@[expose] public section

/-! Exact finite-dimensional lifting.  A chart whose tangent columns span
the kernel of the structural equations lifts its constrained stationarity
to ambient stationarity.  The two nonsingularity hypotheses are ordinary
mathematical hypotheses to be discharged by actual rational residual
certificates; no small numerical residual is treated as a zero equation. -/
namespace DiskCovering.N27.Lower.Energy.ConormalLift
noncomputable section
open scoped BigOperators Matrix

variable {P N E K : Type*}
variable [Fintype P] [Fintype N] [Fintype E] [Fintype K]
variable [DecidableEq P] [DecidableEq N] [DecidableEq E] [DecidableEq K]

private theorem transpose_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : IsUnit A) : IsUnit A.transpose := by
  apply (Matrix.isUnit_iff_isUnit_det A.transpose).mpr
  simpa only [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det A).mp hA

/-- Exact conormal lifting for a graph chart.  The `N` coordinates can be
eliminated by the structural rows, and the chart columns are independent
in the remaining `P` coordinates. -/
theorem conormal_lift
    (S : Matrix N (P ⊕ N) ℝ) (H : Matrix (P ⊕ N) P ℝ)
    (l : (P ⊕ N) → ℝ)
    (hSH : S*H = 0)
    (hSN : IsUnit (S.submatrix id Sum.inr))
    (hHP : IsUnit (H.submatrix Sum.inl id))
    (hlH : H.transpose *ᵥ l = 0) :
    ∃ μ : N → ℝ, S.transpose *ᵥ μ = l := by
  let B : Matrix N N ℝ := S.submatrix id Sum.inr
  let μ : N → ℝ := B.transpose⁻¹ *ᵥ (fun j => l (.inr j))
  have hB : IsUnit B.transpose := transpose_isUnit B hSN
  have hμ : B.transpose *ᵥ μ = fun j => l (.inr j) := by
    dsimp only [μ]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det B.transpose).mp hB),
      Matrix.one_mulVec]
  let d : (P ⊕ N) → ℝ := l-S.transpose *ᵥ μ
  have hdN (j : N) : d (.inr j) = 0 := by
    have he := congrFun hμ j
    change (∑ i, S i (.inr j)*μ i) = l (.inr j) at he
    change l (.inr j)-(∑ i, S i (.inr j)*μ i) = 0
    exact sub_eq_zero.mpr he.symm
  have hdH : H.transpose *ᵥ d = 0 := by
    dsimp only [d]
    rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,← Matrix.transpose_mul,hSH]
    simp only [Matrix.transpose_zero,Matrix.zero_mulVec,sub_zero,hlH]
  have hP : (H.submatrix Sum.inl id).transpose *ᵥ (fun j => d (.inl j)) = 0 := by
    ext i
    have he := congrFun hdH i
    simpa only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,
      Matrix.submatrix_apply,id_eq,Fintype.sum_sum_type,hdN,mul_zero,
      Finset.sum_const_zero,add_zero,Pi.zero_apply] using he
  have hdP : (fun j => d (.inl j)) = 0 := by
    apply (Matrix.mulVec_injective_iff_isUnit.mpr
      (transpose_isUnit (H.submatrix Sum.inl id) hHP))
    simpa only [Matrix.mulVec_zero] using hP
  refine ⟨μ,?_⟩
  ext i
  have hd : d i = 0 := by
    cases i with
    | inl j => exact congrFun hdP j
    | inr j => exact hdN j
  exact (sub_eq_zero.mp hd).symm

omit [DecidableEq E] [DecidableEq K] in
/-- Lift the source's three exact chart multipliers to an exact ambient
stress.  All dimensions and matrices are explicit; the statement does not
assume an ambient stress or a local-optimality theorem. -/
theorem stationarity_lift
    (A : Matrix E (P ⊕ N) ℝ)
    (R : Matrix N E ℝ) (T : Matrix K E ℝ)
    (H : Matrix (P ⊕ N) P ℝ) (J : Matrix K P ℝ)
    (objective : (P ⊕ N) → ℝ) (η : K → ℝ)
    (hRH : (R*A)*H = 0)
    (hTH : (T*A)*H = J)
    (hRN : IsUnit ((R*A).submatrix id Sum.inr))
    (hHP : IsUnit (H.submatrix Sum.inl id))
    (hstationary : J.transpose *ᵥ η = H.transpose *ᵥ objective) :
    ∃ lam : E → ℝ, A.transpose *ᵥ lam = objective := by
  let l : (P ⊕ N) → ℝ := objective-(T*A).transpose *ᵥ η
  have hlH : H.transpose *ᵥ l = 0 := by
    dsimp only [l]
    rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,← Matrix.transpose_mul,
      hTH,hstationary,sub_self]
  obtain ⟨μ,hμ⟩ := conormal_lift (R*A) H l hRH hRN hHP hlH
  refine ⟨R.transpose *ᵥ μ+T.transpose *ᵥ η,?_⟩
  rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    ← Matrix.transpose_mul,← Matrix.transpose_mul,hμ]
  exact sub_add_cancel _ _

end
end DiskCovering.N27.Lower.Energy.ConormalLift

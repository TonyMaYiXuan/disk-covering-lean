module

public import DiskCovering.N25.Lower.Candidate.SixthMatrix
public import DiskCovering.Energy.Analytic.BernsteinCosine

@[expose] public section

/-! The continuous quadratic-form interface shared by full-index and D8
representative certificate providers. No reverse implication from positivity
to an LDL algorithm is used. -/
namespace DiskCovering.N25.Lower.Candidate.Sixth

open scoped BigOperators
open Energy.Simplex.SimplexBernstein
noncomputable section

def reducedFrequency (f : FourierCertificate) (m : Mode) (i : Fin 15) : ℝ :=
  frequency f m i.succ

theorem coefficientMatrix_quadratic (c : Certificate) (f : FourierCertificate)
    (t : Index) (h : Direction) :
    quadraticForm ((coefficientMatrix c f t).map ((↑) : ℚ → ℝ)) h =
      ∑ m : Mode, ((coefficientNumerator c m t : ℝ)/(matrixScale : ℝ))*
        (Energy.Analytic.CosinePolynomial.phase (reducedFrequency f m) h)^2 := by
  have hm : (coefficientMatrix c f t).map ((↑) : ℚ → ℝ) =
      ∑ m : Mode, ((coefficientNumerator c m t : ℝ)/(matrixScale : ℝ)) •
        Energy.Analytic.BernsteinCosine.rankOne (reducedFrequency f m) := by
    ext i j
    simp only [Matrix.map_apply,coefficientMatrix,matrixNumerator,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      Energy.Analytic.BernsteinCosine.rankOne,reducedFrequency]
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [hm]
  simpa only [Energy.Analytic.CosinePolynomial.phase] using
    Energy.Analytic.BernsteinCosine.quadraticForm_sum_smul
      (fun m : Mode => (coefficientNumerator c m t : ℝ)/(matrixScale : ℝ))
      (reducedFrequency f) h

/-- Any checked rational matrix shift gives its stated real lower bound. -/
theorem coefficientMatrix_lower_of_check (c : Certificate) (f : FourierCertificate)
    (t : Index) (δ : ℚ)
    (hcheck : Exact.Matrix.RationalLDL.check
      (coefficientMatrix c f t - δ • (1 : Matrix (Fin 15) (Fin 15) ℚ)) = true)
    (h : Direction) :
    (δ : ℝ)*(∑ i : Fin 15, h i^2) ≤
      quadraticForm ((coefficientMatrix c f t).map ((↑) : ℚ → ℝ)) h := by
  have hpos := Exact.Matrix.RationalLDL.check_sound _ hcheck
  have hmap :
      ((coefficientMatrix c f t - δ • (1 : Matrix (Fin 15) (Fin 15) ℚ)).map
        ((↑) : ℚ → ℝ)) =
      (coefficientMatrix c f t).map ((↑) : ℚ → ℝ) -
        (δ : ℝ) • (1 : Matrix (Fin 15) (Fin 15) ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.map_apply]
    · simp [Matrix.map_apply,hij]
  rw [hmap] at hpos
  have hq := hpos.posSemidef.dotProduct_mulVec_nonneg h
  change 0 ≤ quadraticForm _ h at hq
  rw [quadraticForm_sub_smul_one] at hq
  linarith

/-- The downstream analytic proof needs this inequality, not a particular
factorization algorithm to succeed on all transported matrices. -/
def MatrixLower (c : Certificate) (f : FourierCertificate) : Prop :=
  ∀ t : Index, ∀ h : Direction,
    ((gamma : ℝ)+(eta : ℝ))*(∑ i : Fin 15, h i^2) ≤
      quadraticForm ((coefficientMatrix c f t).map ((↑) : ℚ → ℝ)) h

theorem matrixLower_of_all_checks (c : Certificate) (f : FourierCertificate)
    (hc : checkMatrices c f = true) : MatrixLower c f := by
  simp only [checkMatrices, checkIndices_eq_true] at hc
  intro t h
  simpa only [Rat.cast_add] using coefficientMatrix_lower_of_check c f t
    (gamma+eta) (hc t) h

end
end DiskCovering.N25.Lower.Candidate.Sixth

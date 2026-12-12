module

public import DiskCovering.N25.Lower.Candidate.SixthRounding
public import DiskCovering.N25.Lower.Candidate.SixthQuadratic
public import DiskCovering.Energy.Analytic.BernsteinCosine

@[expose] public section

/-! From a uniform coefficient-matrix lower bound to the true Hessian on
 the entire cap simplex. Both the full-index and D8 representative providers
 use this parameterized theorem. Actual finite gates are instantiated in
 `SixthActual`, after the analytic proof has been checked. -/
namespace DiskCovering.N25.Lower.Candidate.Sixth
open Root (radius)

open scoped BigOperators
open Energy.Simplex.SimplexBernstein
noncomputable section

theorem matrix_lower (c : Certificate) (f : FourierCertificate)
    (hmatrices : checkMatrices c f = true) (t : Index) (h : Direction) :
    ((gamma : ℝ)+(eta : ℝ))*(∑ i : Fin 15, h i^2) ≤
      ∑ m : Mode, ((coefficientNumerator c m t : ℝ)/(matrixScale : ℝ))*
        (Energy.Analytic.CosinePolynomial.phase (reducedFrequency f m) h)^2 := by
  simpa only [coefficientMatrix_quadratic] using matrixLower_of_all_checks c f hmatrices t h

theorem directional_rounding_budget (c : Certificate) (f : FourierCertificate)
    (hbudget : checkBudget c f = true) (h : Direction) :
    (∑ m : Mode, (roundingError c m : ℝ)*
      (Energy.Analytic.CosinePolynomial.phase (reducedFrequency f m) h)^2) ≤
      (eta : ℝ)*∑ i : Fin 15, h i^2 := by
  have hnorm : 0 ≤ ∑ i : Fin 15, h i^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc
    _ ≤ (∑ m : Mode, (roundingError c m : ℝ)*
        ∑ i : Fin 15, (frequency f m i.succ : ℝ)^2) * ∑ i : Fin 15, h i^2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro m _
      have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 15))
        (reducedFrequency f m) h
      calc
        _ ≤ (roundingError c m : ℝ)*
            ((∑ i : Fin 15, (frequency f m i.succ : ℝ)^2)*∑ i : Fin 15, h i^2) :=
          mul_le_mul_of_nonneg_left hc (roundingError_nonneg c m)
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (rounding_budget c f hbudget) hnorm

theorem polarized_quadratic_lower_of_matrixLower (c : Certificate) (f : FourierCertificate)
    (hphase : checkPhase c f = true) (htrig : checkTrig c = true)
    (htables : checkTables c = true) (hrounded : checkRounded c f = true)
    (hbudget : checkBudget c f = true) (hmatrices : MatrixLower c f)
    (t : Fin 6 → Anchor) (h : Direction) :
    (gamma : ℝ)*(∑ i : Fin 15, h i^2) ≤
      ∑ m : Mode,
        (-coefficient f m*Energy.Analytic.TrigonometricSixth.polar (vertexOffset c m) (center c m) t -
          |coefficient f m| * (radius c m)^7/5040)*
          (Energy.Analytic.CosinePolynomial.phase (reducedFrequency f m) h)^2 := by
  have hfinite := hmatrices (tupleIndex t) h
  rw [coefficientMatrix_quadratic] at hfinite
  have herr := directional_rounding_budget c f hbudget h
  have hround := Finset.sum_le_sum (fun m (_ : m ∈ (Finset.univ : Finset Mode)) =>
    mul_le_mul_of_nonneg_right
      (coefficient_lower c f hphase htrig htables hrounded hbudget m t)
      (sq_nonneg (Energy.Analytic.CosinePolynomial.phase (reducedFrequency f m) h)))
  simp only [sub_mul,Finset.sum_sub_distrib] at hround ⊢
  linarith

theorem phase_remove_zero (f : FourierCertificate) (m : Mode)
    (h : Angle) (hzero : h 0 = 0) :
    Energy.Analytic.CosinePolynomial.phase (frequencyR f m) h =
      Energy.Analytic.CosinePolynomial.phase (reducedFrequency f m) (fun i => h i.succ) := by
  simp [Energy.Analytic.CosinePolynomial.phase,Fin.sum_univ_succ,hzero,frequencyR,reducedFrequency]

theorem second_curvature_of_matrixLower (c : Certificate) (f : FourierCertificate)
    (hphase : checkPhase c f = true) (htrig : checkTrig c = true)
    (htables : checkTables c = true) (hrounded : checkRounded c f = true)
    (hbudget : checkBudget c f = true) (hmatrices : MatrixLower c f)
    (θ : Angle) (hθ : CapSimplex θ) (h : Angle) (hzero : h 0 = 0) :
    (gamma : ℝ)*(∑ i : Fin 15, h i.succ^2) ≤ fourierSecond f θ h := by
  have hsecond := Energy.Analytic.TrigonometricSixth.second_lower
    (simplexCoordinates θ) (simplexCoordinates_nonneg hθ) (simplexCoordinates_sum hθ)
    (coefficient f) (center c) (radius c) (vertexOffset c) (reducedFrequency f)
    (fun i => h i.succ) (gamma : ℝ)
    (vertexOffset_abs c f hphase)
    (fun t => polarized_quadratic_lower_of_matrixLower c f hphase htrig htables hrounded
      hbudget hmatrices t (fun i => h i.succ))
  have heq :
      (∑ m : Mode, -coefficient f m*
        Real.cos (center c m+∑ i : Anchor, simplexCoordinates θ i*vertexOffset c m i)*
          (Energy.Analytic.CosinePolynomial.phase (reducedFrequency f m) (fun i => h i.succ))^2) =
        fourierSecond f θ h := by
    unfold fourierSecond Energy.Analytic.CosinePolynomial.second
    apply Finset.sum_congr rfl
    intro m _
    rw [phase_identity c f hphase θ hθ m,phase_remove_zero f m h hzero]
  rwa [heq] at hsecond

/-- Compatibility provider for the original all-index checker. -/
theorem second_curvature (c : Certificate) (f : FourierCertificate)
    (hphase : checkPhase c f = true) (htrig : checkTrig c = true)
    (htables : checkTables c = true) (hrounded : checkRounded c f = true)
    (hbudget : checkBudget c f = true) (hmatrices : checkMatrices c f = true)
    (θ : Angle) (hθ : CapSimplex θ) (h : Angle) (hzero : h 0 = 0) :
    (gamma : ℝ)*(∑ i : Fin 15, h i.succ^2) ≤ fourierSecond f θ h :=
  second_curvature_of_matrixLower c f hphase htrig htables hrounded hbudget
    (matrixLower_of_all_checks c f hmatrices) θ hθ h hzero

/-- The single pure certificate gate certifies the actual continuous second
derivative, on the whole simplex and for every gauge-fixed direction. -/
theorem sound (c : Certificate) (f : FourierCertificate) (hc : check c f = true)
    (θ : Angle) (hθ : CapSimplex θ) (h : Angle) (hzero : h 0 = 0) :
    (gamma : ℝ)*(∑ i : Fin 15, h i.succ^2) ≤ fourierSecond f θ h := by
  have hall : checkPhase c f = true ∧ checkTrig c = true ∧
      checkTables c = true ∧ checkRounded c f = true ∧
      checkBudget c f = true ∧ checkMatrices c f = true := by
    simpa only [check,Bool.and_eq_true_iff,and_assoc] using hc
  obtain ⟨hphase,htrig,htables,hrounded,hbudget,hmatrices⟩ := hall
  exact second_curvature c f hphase htrig htables hrounded hbudget hmatrices θ hθ h hzero

end
end DiskCovering.N25.Lower.Candidate.Sixth

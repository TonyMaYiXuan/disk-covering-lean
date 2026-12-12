module

public import DiskCovering.N24.Lower.Candidate.Realization
public import DiskCovering.Energy.Harmonic.HarmonicRawPolynomial
public import DiskCovering.Energy.Harmonic.HarmonicFourierDifferential
public import DiskCovering.Energy.Harmonic.TargetVarianceAnalysis
public import DiskCovering.N24.Lower.Energy.CosineQuadraticLower

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate
open DiskCovering.Energy.Harmonic (targetVarianceGap)
open scoped BigOperators
open DiskCovering.Energy.Harmonic.HarmonicFourier DiskCovering.Energy.Harmonic.HarmonicTensorBounds
noncomputable section

abbrev Mode := RawMode 15
abbrev Response := Matrix (Fin 43) Anchor ℝ

def trueCoefficients (w : Rod → ℝ) (T : Response) (r : ℝ) : Mode → ℝ :=
  let D := difference edges (DiskCovering.Energy.Harmonic.DirichletResponse.fullResponse T)
  Sum.elim ((4/5 : ℝ) • quadraticMoment w D)
    (((1/10 : ℝ) / r^2) • quarticMoment w D)

def potential (w : Rod → ℝ) (T : Response) (r : ℝ) (θ : Anchor → ℝ) :=
  targetVarianceGap edges w (realization (DiskCovering.Energy.Harmonic.DirichletResponse.fullResponse T) θ) r (1/10)

private theorem evaluate_modes {n : ℕ} {E : Type*} [Fintype E]
    (w : E → ℝ) (D : E → Fin n → ℝ) (a b : ℝ) (θ : Fin n → ℝ) :
    DiskCovering.Energy.Analytic.CosinePolynomial.evaluate rawFrequencyReal
      (Sum.elim (a • quadraticMoment w D) (b • quarticMoment w D)) θ =
      a * (∑ e, w e * DiskCovering.Energy.Harmonic.HarmonicFourier.quadratic (D e) θ) +
        b * (∑ e, w e * DiskCovering.Energy.Harmonic.HarmonicFourier.quartic (D e) θ) := by
  unfold DiskCovering.Energy.Analytic.CosinePolynomial.evaluate
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply,
    smul_eq_mul, raw_phase_pair, raw_phase_fourth, mul_assoc, ← Finset.mul_sum]
  congr 1
  · congr 1
    rw [quadraticMoment, weighted_pairing]
    apply Finset.sum_congr rfl
    intro e _
    congr 1
    simp [DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quadratic,tensor,DiskCovering.Energy.Harmonic.HarmonicFourier.quadratic,Fintype.sum_prod_type]
  · congr 1
    rw [quarticMoment,weighted_pairing]
    apply Finset.sum_congr rfl
    intro e _
    congr 1
    simp only [DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quartic,DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quadratic,tensor,
      Fintype.sum_prod_type,DiskCovering.Energy.Harmonic.HarmonicFourier.quartic]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring

/-- Exact Fourier expansion for the actual N24 parameter, including the constant. -/
theorem potential_eq (w : Rod → ℝ) (T : Response) (r : ℝ) (θ : Anchor → ℝ)
    (hr : r ≠ 0) (hw : ∑ e, w e = 1) :
    potential w T r θ = DiskCovering.Energy.Analytic.CosinePolynomial.evaluate rawFrequencyReal (trueCoefficients w T r) θ
      + ((1/10 : ℝ)-1)*r^2 := by
  let D := difference edges (DiskCovering.Energy.Harmonic.DirichletResponse.fullResponse T)
  have he :
      DiskCovering.Energy.Analytic.CosinePolynomial.evaluate rawFrequencyReal (trueCoefficients w T r) θ =
      (4/5 : ℝ) * (∑ e, w e * DiskCovering.Energy.Harmonic.HarmonicFourier.quadratic (D e) θ) +
        ((1/10 : ℝ)/r^2) * (∑ e, w e * DiskCovering.Energy.Harmonic.HarmonicFourier.quartic (D e) θ) := by
    exact evaluate_modes w D (4/5) ((1/10)/r^2) θ
  rw [he]
  unfold potential
  rw [targetVariance_expansion edges w (DiskCovering.Energy.Harmonic.DirichletResponse.fullResponse T) θ r (1/10) hr hw]
  norm_num [D]

end
end DiskCovering.N24.Lower.Candidate

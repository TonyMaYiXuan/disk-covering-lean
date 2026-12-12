module

public import DiskCovering.Energy.Harmonic.HarmonicRawPolynomial
public import DiskCovering.N11.Lower.Candidate.SixthCoefficientBounds

@[expose] public section

/-! N11-only c=1/6 polynomial identities. RawMode, raw frequencies,
phase bounds and the generic second-derivative error theorem remain the
original shared definitions. -/
namespace DiskCovering.N11.Lower.Candidate.CandidateSixthRaw11
open Energy.Harmonic (targetVarianceGap)
open scoped BigOperators
open Energy.Harmonic.HarmonicFourier Energy.Harmonic.HarmonicTensorBounds
noncomputable section

theorem raw_evaluate {n : ℕ} {E : Type*} [Fintype E]
    (w : E → ℝ) (D : E → Fin n → ℝ) (target : ℝ) (θ : Fin n → ℝ) :
    Energy.Analytic.CosinePolynomial.evaluate rawFrequencyReal (DiskCovering.N11.Lower.Candidate.CandidateSixthTensor11.strengthenedCoefficients w D target) θ =
      (2/3 : ℝ) * (∑ e, w e * Energy.Harmonic.HarmonicFourier.quadratic (D e) θ) +
        ((1/6 : ℝ)/target) * (∑ e, w e * Energy.Harmonic.HarmonicFourier.quartic (D e) θ) := by
  unfold Energy.Analytic.CosinePolynomial.evaluate
  rw [Fintype.sum_sum_type]
  simp only [DiskCovering.N11.Lower.Candidate.CandidateSixthTensor11.strengthenedCoefficients, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply,
    smul_eq_mul, raw_phase_pair, raw_phase_fourth, mul_assoc, ← Finset.mul_sum]
  congr 1
  · congr 1
    rw [quadraticMoment, weighted_pairing]
    apply Finset.sum_congr rfl
    intro e _
    congr 1
    simp [Energy.Harmonic.HarmonicTensorBounds.quadratic, tensor, Energy.Harmonic.HarmonicFourier.quadratic, Fintype.sum_prod_type]
  · congr 1
    rw [quarticMoment, weighted_pairing]
    apply Finset.sum_congr rfl
    intro e _
    congr 1
    simp only [Energy.Harmonic.HarmonicTensorBounds.quartic, Energy.Harmonic.HarmonicTensorBounds.quadratic, tensor,
      Fintype.sum_prod_type, Energy.Harmonic.HarmonicFourier.quartic]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring

theorem raw_targetVariance {n : ℕ} {E V : Type*} [Fintype E]
    (edges : E → V × V) (w : E → ℝ) (T : V → Fin n → ℝ)
    (θ : Fin n → ℝ) (r : ℝ) (hr : r ≠ 0) (hsum : ∑ e, w e = 1) :
    targetVarianceGap edges w (realization T θ) r (1/6) =
      Energy.Analytic.CosinePolynomial.evaluate rawFrequencyReal
        (DiskCovering.N11.Lower.Candidate.CandidateSixthTensor11.strengthenedCoefficients w (difference edges T) (r^2)) θ + ((1/6 : ℝ)-1)*r^2 := by
  rw [targetVariance_expansion edges w T θ r (1/6) hr hsum, raw_evaluate]
  norm_num

end
end DiskCovering.N11.Lower.Candidate.CandidateSixthRaw11

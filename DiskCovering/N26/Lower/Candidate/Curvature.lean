module

public import DiskCovering.N26.Lower.Candidate.FourDirections
public import DiskCovering.N26.Lower.Candidate.FirstVariation
public import DiskCovering.Energy.Harmonic.HarmonicRawPolynomial
public import DiskCovering.Energy.Harmonic.TargetVarianceAnalysis

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate
open Energy.Harmonic (targetVarianceGap targetVarianceGap_zero_of_contacts)
open Geometry.Basic (dot)
open scoped BigOperators
open Energy.Harmonic.HarmonicFourier
noncomputable section

/-- Actual quadratic and quartic moments for the coefficient 1/7, before
    the exact Fourier frequencies are grouped. No enumeration is evaluated here. -/
def moments (w : Rod → ℝ) (D : Rod → Anchor → ℝ) (s : ℝ) : RawMode 16 → ℝ :=
  Sum.elim ((5/7 : ℝ) • Energy.Harmonic.HarmonicTensorBounds.quadraticMoment w D)
    (((1/7 : ℝ)/s) • Energy.Harmonic.HarmonicTensorBounds.quarticMoment w D)

theorem moments_evaluate (w : Rod → ℝ) (D : Rod → Anchor → ℝ) (s : ℝ) (θ : Anchor → ℝ) :
    Energy.Analytic.CosinePolynomial.evaluate rawFrequencyReal (moments w D s) θ =
      (5/7 : ℝ) * (∑ e, w e * quadratic (D e) θ) +
      ((1/7 : ℝ)/s) * (∑ e, w e * quartic (D e) θ) := by
  unfold Energy.Analytic.CosinePolynomial.evaluate
  rw [Fintype.sum_sum_type]
  simp only [moments, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
    raw_phase_pair, raw_phase_fourth, mul_assoc, ← Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · apply congrArg ((5/7 : ℝ) * ·)
    rw [Energy.Harmonic.HarmonicTensorBounds.quadraticMoment, weighted_pairing]
    apply Finset.sum_congr rfl
    intro e _
    apply congrArg (w e * ·)
    simp [Energy.Harmonic.HarmonicTensorBounds.quadratic, Energy.Harmonic.HarmonicTensorBounds.tensor, quadratic,
      Fintype.sum_prod_type]
  · apply congrArg (((1/7 : ℝ)/s) * ·)
    rw [Energy.Harmonic.HarmonicTensorBounds.quarticMoment, weighted_pairing]
    apply Finset.sum_congr rfl
    intro e _
    apply congrArg (w e * ·)
    simp only [Energy.Harmonic.HarmonicTensorBounds.quartic, Energy.Harmonic.HarmonicTensorBounds.quadratic,
      Energy.Harmonic.HarmonicTensorBounds.tensor, Fintype.sum_prod_type, quartic]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring

theorem variance_moments (w : Rod → ℝ) (T : Node → Anchor → ℝ)
    (θ : Anchor → ℝ) (r : ℝ) (hr : r ≠ 0) (hs : ∑ e, w e = 1) :
    targetVarianceGap edge w (realization T θ) r (1/7) =
      Energy.Analytic.CosinePolynomial.evaluate rawFrequencyReal (moments w (difference edge T) (r^2)) θ +
        ((1/7 : ℝ)-1)*r^2 := by
  rw [targetVariance_expansion edge w T θ r (1/7) hr hs, moments_evaluate]
  ring

/-- At a stationary realization with equal rods the certified Hessian sign
    on its entire segment implies nonnegativity of the true geometric gap. -/
theorem endpoint_gap (w : Rod → ℝ) (T : Node → Anchor → ℝ) (θ h : Anchor → ℝ)
    (r : ℝ) (hr : r ≠ 0) (hs : ∑ e, w e = 1)
    (hc : ∀ e, sqDist (realization T θ (edge e).1) (realization T θ (edge e).2) = r^2)
    (hwk : ∀ v, dot (nodeForce w (realization T θ) v) (velocity T θ h v) = 0)
    (hcurv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ Energy.Analytic.CosinePolynomial.second rawFrequencyReal (moments w (difference edge T) (r^2))
        (Energy.Analytic.CosinePolynomial.line θ h t) h) :
    0 ≤ targetVarianceGap edge w (realization T (Energy.Analytic.CosinePolynomial.line θ h 1)) r (1/7) := by
  let C := moments w (difference edge T) (r^2)
  let K := ((1/7 : ℝ)-1)*r^2
  have hid : (fun t => targetVarianceGap edge w
          (realization T (Energy.Analytic.CosinePolynomial.line θ h t)) r (1/7)) =
      (fun t => Energy.Analytic.CosinePolynomial.evaluate rawFrequencyReal C (Energy.Analytic.CosinePolynomial.line θ h t)+K) :=
    funext fun t => variance_moments w T _ r hr hs
  have hd := targetVariance_line_zero_deriv edge w T θ h r (1/7) hc hwk
  rw [hid] at hd
  have he := (Energy.Analytic.CosinePolynomial.evaluate_line_deriv rawFrequencyReal C θ h 0).add_const K
  have hfirst : Energy.Analytic.CosinePolynomial.first rawFrequencyReal C θ h = 0 := by
    simpa only [Energy.Analytic.CosinePolynomial.line_zero] using he.unique hd
  have hmin := Energy.Analytic.CosinePolynomial.line_minimum rawFrequencyReal C θ h hcurv hfirst
  have hzero := targetVarianceGap_zero_of_contacts edge w (realization T θ) r (1/7) hs hc
  rw [variance_moments w T θ r hr hs] at hzero
  rw [variance_moments w T _ r hr hs]
  dsimp [C] at hmin
  linarith

end
end DiskCovering.N26.Lower.Candidate

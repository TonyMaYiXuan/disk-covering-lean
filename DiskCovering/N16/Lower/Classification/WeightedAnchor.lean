module

public import DiskCovering.N16.Lower.Classification.SmallCyclePrice

@[expose] public section

/-! Weighted near/far anchor bounds used by the Q ear price. -/

set_option maxHeartbeats 0

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open scoped RealInnerProductSpace
open DiskCovering
open DiskCovering.N16.Lower.Classification.Model
open InnerProductGeometry

noncomputable section

/-- Squared norm of a weighted pair of unit-circle anchors. -/
theorem weighted_circle_norm_sq (θ₀ θ₁ lam : ℝ) :
    ‖lam • pointComplex (circlePoint θ₀) + (1-lam) • pointComplex (circlePoint θ₁)‖^2 =
      lam^2+(1-lam)^2+2*lam*(1-lam)*Real.cos (θ₁-θ₀) := by
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, pointComplex, circlePoint]
  simp only [smul_eq_mul, ← pow_two]
  have hpoly :
      (lam*Real.cos θ₀+(1-lam)*Real.cos θ₁)^2 +
        (lam*Real.sin θ₀+(1-lam)*Real.sin θ₁)^2 =
      lam^2*(Real.cos θ₀^2+Real.sin θ₀^2) +
        (1-lam)^2*(Real.cos θ₁^2+Real.sin θ₁^2) +
        2*lam*(1-lam)*(Real.cos θ₁*Real.cos θ₀+Real.sin θ₁*Real.sin θ₀) := by ring
  rw [hpoly, Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, ← Real.cos_sub]
  ring

/-- Two rods of lengths `r` and `3r` bound the owner's distance from the
    origin using any nonnegative weighting of the two actual anchors. -/
theorem owner_norm_of_weighted_anchors
    (q₀ q₁ b : ℂ) (r lam C T : ℝ)
    (hr : 0 ≤ r) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hC : T ≤ C)
    (hq₀ : ‖q₀‖ = 1) (hq₁ : ‖q₁‖ = 1)
    (hrod₀ : ‖q₀-b‖ ≤ r) (hrod₁ : ‖q₁-b‖ ≤ 3*r)
    (hsum : ‖lam • q₀+(1-lam) • q₁‖ ≤ C)
    (hstrict : (9-8*lam)*r^2 < 1+T^2-2*C*T) :
    T < ‖b‖ := by
  have hsq₀ : ‖q₀-b‖^2 ≤ r^2 := by nlinarith [norm_nonneg (q₀-b)]
  have hsq₁ : ‖q₁-b‖^2 ≤ (3*r)^2 := by nlinarith [norm_nonneg (q₁-b)]
  have he₀ := norm_sub_sq_real q₀ b
  have he₁ := norm_sub_sq_real q₁ b
  have hwe₀ := congrArg (fun t : ℝ => lam*t) he₀
  have hwe₁ := congrArg (fun t : ℝ => (1-lam)*t) he₁
  rw [hq₀] at hwe₀
  rw [hq₁] at hwe₁
  have hw₀ := mul_le_mul_of_nonneg_left hsq₀ hlam0
  have hw₁ := mul_le_mul_of_nonneg_left hsq₁ (sub_nonneg.mpr hlam1)
  have hcauchy := real_inner_le_norm (lam • q₀+(1-lam) • q₁) b
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at hcauchy
  have hmul := mul_le_mul_of_nonneg_right hsum (norm_nonneg b)
  have hquad : 1+‖b‖^2-2*C*‖b‖ ≤ (9-8*lam)*r^2 := by nlinarith
  by_contra hn
  have hbt : ‖b‖ ≤ T := le_of_not_gt hn
  have hprod : 0 ≤ (T-‖b‖)*(2*C-T-‖b‖) :=
    mul_nonneg (sub_nonneg.mpr hbt) (by linarith)
  nlinarith

end
end DiskCovering.N16.Lower.Classification

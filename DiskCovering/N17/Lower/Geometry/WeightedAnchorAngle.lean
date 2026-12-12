module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.N17.Lower.Geometry.WeightedAnchorAngle

/-- All convex weights impose the sum of the two angular caps. The weight
chosen in the proof cancels the transverse components of two positive angles. -/
theorem le_add {θ α β : ℝ} (hθ : θ < Real.pi / 2) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (h : ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      w * Real.cos α + (1-w) * Real.cos β ≤
        Real.sqrt (w^2 + (1-w)^2 + 2*w*(1-w)*Real.cos θ)) :
    θ ≤ α + β := by
  by_contra! hn
  let φ := α + (θ-α-β)/2
  let ψ := β + (θ-α-β)/2
  have hφ : α < φ := by dsimp [φ]; linarith
  have hψ : β < ψ := by dsimp [ψ]; linarith
  have hsum : φ + ψ = θ := by dsimp [φ, ψ]; ring
  have hφ₀ := ha.trans_lt hφ
  have hψ₀ := hb.trans_lt hψ
  have hφ₁ : φ < Real.pi/2 := by linarith
  have hψ₁ : ψ < Real.pi/2 := by linarith
  have hsφ := Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith [Real.pi_pos])
  have hsψ := Real.sin_pos_of_pos_of_lt_pi hψ₀ (by linarith [Real.pi_pos])
  let w := Real.sin ψ / (Real.sin φ + Real.sin ψ)
  have hw : 0 < w := div_pos hsψ (add_pos hsφ hsψ)
  have hw' : w < 1 := (div_lt_one (add_pos hsφ hsψ)).mpr (by linarith)
  have hcancel : w * Real.sin φ = (1-w)*Real.sin ψ := by
    dsimp [w]
    field_simp [ne_of_gt (add_pos hsφ hsψ)]
    ring
  let c := w * Real.cos φ + (1-w)*Real.cos ψ
  have hc : 0 ≤ c := by
    exact add_nonneg
      (mul_nonneg hw.le (Real.cos_nonneg_of_mem_Icc ⟨by linarith, hφ₁.le⟩))
      (mul_nonneg (by linarith) (Real.cos_nonneg_of_mem_Icc ⟨by linarith, hψ₁.le⟩))
  have hsq : w^2 + (1-w)^2 + 2*w*(1-w)*Real.cos θ = c^2 := by
    rw [← hsum, Real.cos_add]
    dsimp [c]
    linear_combination
      -(w^2) * Real.sin_sq_add_cos_sq φ -
      (1-w)^2 * Real.sin_sq_add_cos_sq ψ +
      (w*Real.sin φ-(1-w)*Real.sin ψ) * hcancel
  have hle := h w hw.le hw'.le
  rw [hsq, Real.sqrt_sq hc] at hle
  have hl := Real.cos_lt_cos_of_nonneg_of_le_pi ha (by linarith [Real.pi_pos]) hφ
  have hr := Real.cos_lt_cos_of_nonneg_of_le_pi hb (by linarith [Real.pi_pos]) hψ
  exact (not_lt_of_ge hle) (add_lt_add (mul_lt_mul_of_pos_left hl hw)
    (mul_lt_mul_of_pos_left hr (by linarith)))

end DiskCovering.N17.Lower.Geometry.WeightedAnchorAngle

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Exact algebraic facts for the regular-wheel radius. -/

noncomputable section

namespace DiskCovering.Exact.Root.SmallRingAlgebra

def ringRadius (k : ℝ) : ℝ := 1 / (1 + 2 * Real.cos (2 * Real.pi / k))

theorem cosine_bounds {k : ℝ} (hk : 6 < k) :
    1 / 2 < Real.cos (2 * Real.pi / k) ∧
      Real.cos (2 * Real.pi / k) < 1 := by
  have hk0 : 0 < k := by linarith
  have ht0 : 0 < 2 * Real.pi / k := by positivity
  have ht : 2 * Real.pi / k < Real.pi / 3 := by
    apply (div_lt_iff₀ hk0).2
    nlinarith [Real.pi_pos]
  constructor
  · have h := Real.cos_lt_cos_of_nonneg_of_le_pi
      (le_of_lt ht0) (by linarith [Real.pi_pos] : Real.pi / 3 ≤ Real.pi) ht
    simpa only [Real.cos_pi_div_three] using h
  · have h := Real.cos_lt_cos_of_nonneg_of_le_pi
      (by norm_num : (0 : ℝ) ≤ 0)
      (by linarith [Real.pi_pos] : 2 * Real.pi / k ≤ Real.pi) ht0
    simpa only [Real.cos_zero] using h

theorem ringRadius_bounds {k : ℝ} (hk : 6 < k) :
    1 / 3 < ringRadius k ∧ ringRadius k < 1 / 2 := by
  have hc := cosine_bounds hk
  have hd : 0 < 1 + 2 * Real.cos (2 * Real.pi / k) := by linarith
  constructor
  · exact (lt_div_iff₀ hd).2 (by nlinarith [hc.2])
  · exact (div_lt_iff₀ hd).2 (by nlinarith [hc.1])

theorem denominator_ne_zero {k : ℝ} (hk : 6 < k) :
    1 + 2 * Real.cos (2 * Real.pi / k) ≠ 0 := by
  have hc := (cosine_bounds hk).1
  linarith

theorem ringRadius_relation {k : ℝ} (hk : 6 < k) :
    ringRadius k * (1 + 2 * Real.cos (2 * Real.pi / k)) = 1 := by
  unfold ringRadius
  field_simp [denominator_ne_zero hk]

theorem interval_sq_le {x : ℝ} (hx : x ∈ Set.Icc (1 / 3) (1 / 2)) :
    x ^ 2 ≤ 1 / 4 := by
  have hp := mul_nonneg
    (show 0 ≤ (1 / 2 : ℝ) - x by linarith [hx.2])
    (show 0 ≤ (1 / 2 : ℝ) + x by linarith [hx.1])
  nlinarith

theorem interval_mul_le {x y : ℝ}
    (hx : x ∈ Set.Icc (1 / 3) (1 / 2))
    (hy : y ∈ Set.Icc (1 / 3) (1 / 2)) : x * y ≤ 1 / 4 := by
  have h := mul_le_mul hx.2 hy.2
    (show 0 ≤ y by linarith [hy.1]) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  norm_num at h
  exact h

end DiskCovering.Exact.Root.SmallRingAlgebra

end

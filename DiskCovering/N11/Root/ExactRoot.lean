module

public import DiskCovering.N11.Root.LeftEndpoint
public import DiskCovering.N11.Root.RightEndpoint
public import DiskCovering.N11.Root.Derivative

@[expose] public section

namespace DiskCovering.N11.Root
open Exact.Interval.IntervalHorner

noncomputable def lower : ℝ := (lowerNumerator : ℝ) / (denominator : ℝ)
noncomputable def upper : ℝ := (upperNumerator : ℝ) / (denominator : ℝ)

theorem denominator_pos : (0 : ℤ) < denominator :=
  interval_in_unit.1.trans (interval_in_unit.2.1.trans interval_in_unit.2.2)

theorem denominator_real_pos : (0 : ℝ) < denominator := by
  exact_mod_cast denominator_pos

theorem scaled_lower : (denominator : ℝ) * lower = lowerNumerator := by
  unfold lower
  rw [mul_div_cancel₀ _ denominator_real_pos.ne']

theorem scaled_upper : (denominator : ℝ) * upper = upperNumerator := by
  unfold upper
  rw [mul_div_cancel₀ _ denominator_real_pos.ne']

theorem lower_pos : 0 < lower :=
  div_pos (by exact_mod_cast interval_in_unit.1) denominator_real_pos

theorem lower_lt_upper : lower < upper := by
  exact (div_lt_div_iff_of_pos_right denominator_real_pos).mpr
    (by exact_mod_cast interval_in_unit.2.1)

theorem upper_lt_one : upper < 1 := by
  apply (div_lt_iff₀ denominator_real_pos).mpr
  simpa using (show (upperNumerator : ℝ) < denominator by
    exact_mod_cast interval_in_unit.2.2)

theorem left_value_pos : 0 < eval radiusCoeffs lower := by
  have hb := check_sound denominator_pos radiusCoeffs leftEndpointBound
    leftEndpointSteps leftEndpoint_checked (x := lower) (by simp [scaled_lower])
  have hs : (0 : ℝ) < leftEndpointBound.lower := by exact_mod_cast leftEndpoint_sign
  exact (mul_pos_iff_of_pos_left denominator_real_pos).mp (hs.trans_le hb.1)

theorem right_value_neg : eval radiusCoeffs upper < 0 := by
  have hb := check_sound denominator_pos radiusCoeffs rightEndpointBound
    rightEndpointSteps rightEndpoint_checked (x := upper) (by simp [scaled_upper])
  have hs : (rightEndpointBound.upper : ℝ) < 0 := by exact_mod_cast rightEndpoint_sign
  exact neg_of_mul_neg_right (hb.2.trans_lt hs) denominator_real_pos.le

theorem derivative_value_neg {x : ℝ} (hx : x ∈ Set.Icc lower upper) :
    eval (derivativeCoeffs radiusCoeffs) x < 0 := by
  have hxl := mul_le_mul_of_nonneg_left hx.1 denominator_real_pos.le
  have hxu := mul_le_mul_of_nonneg_left hx.2 denominator_real_pos.le
  rw [scaled_lower] at hxl
  rw [scaled_upper] at hxu
  have hb := check_sound denominator_pos (derivativeCoeffs radiusCoeffs) derivativeBound
    derivativeSteps derivative_checked ⟨hxl, hxu⟩
  have hs : (derivativeBound.upper : ℝ) < 0 := by exact_mod_cast derivative_sign
  exact neg_of_mul_neg_right (hb.2.trans_lt hs) denominator_real_pos.le

theorem strictly_decreasing : StrictAntiOn (eval radiusCoeffs) (Set.Icc lower upper) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc lower upper)
    (continuous_eval radiusCoeffs).continuousOn
  intro x hx
  rw [(hasDerivAt_eval radiusCoeffs x).deriv]
  exact derivative_value_neg (interior_subset hx)

/-- Existence and uniqueness of the actual certified 202-degree polynomial root.
No source KKT existence, root-binding claim, or external verifier is assumed. -/
theorem radius_root_exists_unique :
    ∃! r : ℝ, r ∈ Set.Icc lower upper ∧ eval radiusCoeffs r = 0 := by
  obtain ⟨r, hr, hz⟩ := intermediate_value_Icc' lower_lt_upper.le
    (continuous_eval radiusCoeffs).continuousOn
    (show (0 : ℝ) ∈ Set.Icc (eval radiusCoeffs upper) (eval radiusCoeffs lower)
      from ⟨right_value_neg.le, left_value_pos.le⟩)
  refine ⟨r, ⟨hr, hz⟩, ?_⟩
  intro y hy
  exact strictly_decreasing.injOn hy.1 hr (hy.2.trans hz.symm)

noncomputable def radius : ℝ := Classical.choose radius_root_exists_unique

theorem radius_in_interval : radius ∈ Set.Icc lower upper :=
  (Classical.choose_spec radius_root_exists_unique).1.1

theorem radius_equation : eval radiusCoeffs radius = 0 :=
  (Classical.choose_spec radius_root_exists_unique).1.2

theorem radius_positive : 0 < radius := lower_pos.trans_le radius_in_interval.1

theorem radius_lt_one : radius < 1 := radius_in_interval.2.trans_lt upper_lt_one

theorem radius_is_simple : eval (derivativeCoeffs radiusCoeffs) radius ≠ 0 :=
  (derivative_value_neg radius_in_interval).ne


end DiskCovering.N11.Root

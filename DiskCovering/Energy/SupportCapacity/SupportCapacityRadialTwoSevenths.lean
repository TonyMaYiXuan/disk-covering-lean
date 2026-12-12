module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityRadial

@[expose] public section

/-!
# Actual first and second derivatives of the radial owner bound

The curvature estimate is on the full open physical interval.  It is not a
sampled assertion and does not require a derivative oracle.  The factor π is
retained because the owner arc variable is measured in turns.
-/

namespace DiskCovering.Energy.SupportCapacity.RadialCalculus

noncomputable section

/-- Compatibility names for the unique common radial definitions. -/
abbrev radial := DiskCovering.Energy.SupportCapacity.radialT
abbrev radialFirst := DiskCovering.Energy.SupportCapacity.radialFirst
abbrev radialSecond := DiskCovering.Energy.SupportCapacity.radialSecond

theorem radial_eq_radialT (r a : ℝ) : radial r a = DiskCovering.Energy.SupportCapacity.radialT r a := rfl

theorem continuous_radial (r : ℝ) : Continuous (radial r) :=
  DiskCovering.Energy.SupportCapacity.continuous_radialT r

theorem hasDerivAt_radial {r a : ℝ} (hr : r ≠ 0)
    (hrad : Real.sin (Real.pi * a) ^ 2 < r ^ 2) :
    HasDerivAt (radial r) (radialFirst r a) a :=
  DiskCovering.Energy.SupportCapacity.hasDerivAt_radialT hr (sub_pos.mpr hrad)

theorem hasDerivAt_radialFirst {r a : ℝ} (hr : r ≠ 0)
    (hrad : Real.sin (Real.pi * a) ^ 2 < r ^ 2) :
    HasDerivAt (radialFirst r) (radialSecond r a) a :=
  DiskCovering.Energy.SupportCapacity.hasDerivAt_radialFirst hr (sub_pos.mpr hrad)

theorem interior_bounds {r a : ℝ} (hr : 0 < r) (hr' : r ≤ 2 / 7)
    (ha : a ∈ interior (Set.Icc (0 : ℝ) (Real.arcsin r / Real.pi))) :
    0 < Real.sin (Real.pi * a) ∧ 0 < Real.cos (Real.pi * a) ∧
      Real.sin (Real.pi * a) ^ 2 < r ^ 2 := by
  have ha' : 0 < a ∧ a < Real.arcsin r / Real.pi := by
    simpa only [interior_Icc, Set.mem_Ioo] using ha
  have ht0 : 0 < Real.pi * a := mul_pos Real.pi_pos ha'.1
  have htA : Real.pi * a < Real.arcsin r := by
    have := (lt_div_iff₀ Real.pi_pos).mp ha'.2
    linarith
  have hhalfpi := Real.arcsin_le_pi_div_two r
  have htpi : Real.pi * a < Real.pi / 2 := htA.trans_le hhalfpi
  have hs := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])
  have hc := Real.cos_pos_of_mem_Ioo
    (show Real.pi * a ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [Real.pi_pos], htpi⟩)
  have hslt : Real.sin (Real.pi * a) < r := by
    have hh := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi * a) hhalfpi htA
    simpa only [Real.sin_arcsin (by linarith : -1 ≤ r) (by linarith : r ≤ 1)] using hh
  exact ⟨hs, hc, by nlinarith⟩

theorem radial_lower {r a : ℝ} (hr : 0 < r) (hr' : r ≤ 2 / 7)
    (hc : 0 ≤ Real.cos (Real.pi * a))
    (hrad : Real.sin (Real.pi * a) ^ 2 ≤ r ^ 2) : 5 / 2 ≤ radial r a := by
  let s := Real.sin (Real.pi * a)
  let c := Real.cos (Real.pi * a)
  let q := Real.sqrt (r ^ 2 - s ^ 2)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = r ^ 2 - s ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hrad)
  have hqle : q ≤ r := by nlinarith [sq_nonneg s]
  have hcircle : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hgap : 1 - r ≤ c - q := by
    have hprod : 0 ≤ (1 - r) * (r - q) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr hqle)
    have hc0 : 0 ≤ c := hc
    nlinarith
  change 5 / 2 ≤ (c - q) / r
  apply (le_div_iff₀ hr).mpr
  linarith

private theorem normalized_curvature_pos {t v : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hv' : v < 1) :
    0 < t + 2 * v - v ^ 3 - 2 * t * v * (1 - v ^ 2) := by
  have hp : 0 ≤ 1 - 2 * v + 2 * v ^ 3 := by
    have hsq : 0 ≤ (v - 1 / 2) ^ 2 * (v + 1) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith
  have hv2 : v ^ 2 < 1 := by nlinarith
  have hsmall : 0 < v * (2 - v ^ 2) := mul_pos hv (by linarith)
  have hlarge := mul_nonneg ht.le hp
  nlinarith

/-- The substantive inner curvature inequality used for both F and G. -/
theorem radialSecond_gt_twice_square {r a : ℝ}
    (hr : 0 < r) (hr' : r ≤ 2 / 7)
    (ha : a ∈ interior (Set.Icc (0 : ℝ) (Real.arcsin r / Real.pi))) :
    2 * radialFirst r a ^ 2 < radialSecond r a := by
  obtain ⟨hs, hc, hrad⟩ := interior_bounds hr hr' ha
  let s := Real.sin (Real.pi * a)
  let c := Real.cos (Real.pi * a)
  let q := Real.sqrt (r ^ 2 - s ^ 2)
  let t := radial r a
  let v := q / r
  have hq0 : 0 < q := Real.sqrt_pos.mpr (sub_pos.mpr hrad)
  have hq : q ≠ 0 := ne_of_gt hq0
  have hrne := ne_of_gt hr
  have hq2 : q ^ 2 = r ^ 2 - s ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hrad.le)
  have hqle : q < r := by
    have hs0 : 0 < s := hs
    nlinarith
  have hv : 0 < v := div_pos hq0 hr
  have hv' : v < 1 := (div_lt_one hr).mpr hqle
  have ht : 0 < t := lt_of_lt_of_le (by norm_num)
    (radial_lower hr hr' hc.le hrad.le)
  have hcv : c = r * (t + v) := by
    dsimp [t, v, radial, DiskCovering.Energy.SupportCapacity.radialT, DiskCovering.Energy.SupportCapacity.outerRadius,
      DiskCovering.Energy.SupportCapacity.radialRoot, c, q, s]
    field_simp [hrne]
    ring
  have hqv : q = r * v := by dsimp [v]; field_simp [hrne]
  have hsv : s ^ 2 = r ^ 2 * (1 - v ^ 2) := by
    calc
      s ^ 2 = r ^ 2 - q ^ 2 := by linarith [hq2]
      _ = r ^ 2 * (1 - v ^ 2) := by
        dsimp [v]
        field_simp [hrne]
  have hn : 0 < t + 2 * v - v ^ 3 - 2 * t * v * (1 - v ^ 2) :=
    normalized_curvature_pos ht hv hv'
  have hid : c * r ^ 2 + s ^ 2 * q - 2 * s ^ 2 * t * q =
      r ^ 3 * (t + 2 * v - v ^ 3 - 2 * t * v * (1 - v ^ 2)) := by
    rw [hcv, hsv, hqv]
    ring
  have hnum : 0 < c * r ^ 2 + s ^ 2 * q - 2 * s ^ 2 * t * q := by
    rw [hid]
    positivity
  have hdiff : radialSecond r a - 2 * radialFirst r a ^ 2 =
      Real.pi ^ 2 * t / q ^ 3 *
        (c * r ^ 2 + s ^ 2 * q - 2 * s ^ 2 * t * q) := by
    dsimp [radialSecond, radialFirst, DiskCovering.Energy.SupportCapacity.radialSecond,
      DiskCovering.Energy.SupportCapacity.radialFirst, DiskCovering.Energy.SupportCapacity.radialRoot]
    change Real.pi ^ 2 * t * (c * r ^ 2 + s ^ 2 * q) / q ^ 3 -
      2 * (Real.pi * s * t / q) ^ 2 = _
    field_simp [hq]
  have hpositive : 0 < radialSecond r a - 2 * radialFirst r a ^ 2 := by
    rw [hdiff]
    exact mul_pos (div_pos (mul_pos (sq_pos_of_pos Real.pi_pos) ht)
      (pow_pos hq0 _)) hnum
  linarith

end

end DiskCovering.Energy.SupportCapacity.RadialCalculus

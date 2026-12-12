module

public import DiskCovering.N27.Lower.Classification.OneDeepPriceChecker

@[expose] public section

/-! The exact finite price rectangles extend to every actual shell radius.
For the outer tail all concentric terms and the endpoint term decrease;
both the actual and the comparison star terms are identically zero. -/
namespace DiskCovering.N27.Lower.Classification.OneDeepPriceChecker
open DiskCovering.N27.Root (upperRadiusQ upperRadius_pos upperRadius)
open DiskCovering.Exact.Interval DiskCovering.N27.Lower.Classification.OneDeepPriceData DiskCovering.N27.Lower.Classification.OneDeepMass DiskCovering.N27.Lower.Classification.OneDeepTail DiskCovering.Geometry.Circle.HarmonicCircleMass

theorem outerRadius_cast : (outerRadius : ℝ) = DiskCovering.N27.Lower.Classification.OneDeepMass.outerRadius := by
  norm_num [outerRadius, DiskCovering.N27.Lower.Classification.OneDeepPriceData.upper, DiskCovering.N27.Lower.Classification.OneDeepMass.outerRadius,
    upperRadius, upperRadiusQ]
theorem ownerLower_scale : upperRadius * (ownerLower : ℝ) = DiskCovering.N27.Lower.Classification.OneDeepGeometry.tailRadius := by
  norm_num [ownerLower, outerRadius, DiskCovering.N27.Lower.Classification.OneDeepPriceData.upper,
    DiskCovering.N27.Lower.Classification.OneDeepGeometry.tailRadius, upperRadius, upperRadiusQ]
theorem shellLower_cast : (shellLower : ℝ) = DiskCovering.N27.Lower.Classification.OneDeepMass.shellLower := by
  norm_num [shellLower, outerRadius, DiskCovering.N27.Lower.Classification.OneDeepPriceData.upper, DiskCovering.N27.Lower.Classification.OneDeepMass.shellLower,
    DiskCovering.N27.Lower.Classification.OneDeepMass.outerRadius, upperRadius, upperRadiusQ]
theorem ownerLower_gt_two_add_eccentricity :
    (2 : ℝ) + DiskCovering.N27.Lower.Classification.OneDeepMass.eccentricity < (ownerLower : ℝ) := by
  norm_num [ownerLower, outerRadius, DiskCovering.N27.Lower.Classification.OneDeepPriceData.upper,
    DiskCovering.N27.Lower.Classification.OneDeepMass.eccentricity, DiskCovering.N27.Lower.Classification.OneDeepMass.outerRadius, upperRadius, upperRadiusQ]

theorem endpoint_tail {o t : ℝ} (ho : Contains ownerBox o)
    (ht : (ownerLower : ℝ) ≤ t) : endpoint o t ≤ endpoint o ownerLower := by
  rw [endpoint_scale, endpoint_scale]
  have ho' : upperRadius * o ∈ Set.Icc DiskCovering.N27.Lower.Classification.OneDeepGeometry.tailRadius 1 := by
    constructor
    · rw [← ownerLower_scale]
      exact mul_le_mul_of_nonneg_left ho.1 upperRadius_pos.le
    · have h := mul_le_mul_of_nonneg_left ho.2 upperRadius_pos.le
      have he : upperRadius * (outerRadius : ℝ) = 1 := by
        rw [outerRadius_cast]
        unfold DiskCovering.N27.Lower.Classification.OneDeepMass.outerRadius
        field_simp [upperRadius_pos.ne']
      exact h.trans_eq he
  have ht' : DiskCovering.N27.Lower.Classification.OneDeepGeometry.tailRadius ≤ upperRadius * t := by
    rw [← ownerLower_scale]
    exact mul_le_mul_of_nonneg_left ht upperRadius_pos.le
  have h := endpointCapacity_tail ho' ht'
  simpa only [ownerLower_scale, mul_sub, mul_one] using h

theorem beta_tail {radius t : ℝ} (hr0 : 0 < radius) (hr1 : radius ≤ 17 / 5)
    (ht : (ownerLower : ℝ) ≤ t) : beta radius t ≤ beta radius ownerLower := by
  have hleft : beta radius t = circleHalfCapacity (upperRadius * radius) (upperRadius * t) := by
    simpa [upperRadius_pos.ne'] using beta_scale radius (upperRadius * t)
  have hright : beta radius ownerLower =
      circleHalfCapacity (upperRadius * radius) DiskCovering.N27.Lower.Classification.OneDeepGeometry.tailRadius := by
    rw [← ownerLower_scale]
    simpa [upperRadius_pos.ne'] using beta_scale radius (upperRadius * (ownerLower : ℝ))
  rw [hleft, hright]
  apply circleHalfCapacity_tail (mul_pos upperRadius_pos hr0)
  · nlinarith [upperRadius_pos]
  · rw [← ownerLower_scale]
    exact mul_le_mul_of_nonneg_left ht upperRadius_pos.le

theorem radial_tail {r : Row} (h : r.check = true) {t : ℝ}
    (ht : (ownerLower : ℝ) ≤ t) : radialValue r.radial t ≤ radialValue r.radial ownerLower := by
  have hpoint (p : ℚ × ℚ) (hp : p ∈ r.radial) :
      (p.2 : ℝ) * beta p.1 t ≤ (p.2 : ℝ) * beta p.1 ownerLower := by
    obtain ⟨hl, hu, hw⟩ := r.radial_sound h p hp
    have hhigh : (0 : ℝ) ≤ r.high := by
      exact_mod_cast (r.check_sound h).1.trans (r.check_sound h).2.1
    have hlR : (1 : ℝ) + r.high < p.1 := by
      simpa only [Rat.cast_add, Rat.cast_one] using (Rat.cast_lt (K := ℝ)).mpr hl
    have huR : (p.1 : ℝ) ≤ 17 / 5 := by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hu
    have hwR : (0 : ℝ) ≤ p.2 := by exact_mod_cast hw
    exact mul_le_mul_of_nonneg_left (beta_tail (by linarith) huR ht) hwR
  have hsum (rs : List (ℚ × ℚ))
      (hp : ∀ p ∈ rs, (p.2 : ℝ) * beta p.1 t ≤ (p.2 : ℝ) * beta p.1 ownerLower) :
      radialValue rs t ≤ radialValue rs ownerLower := by
    induction rs with
    | nil => simp [radialValue]
    | cons p ps ih =>
      exact add_le_add (hp p (List.mem_cons_self))
        (ih (fun q hq => hp q (List.mem_cons_of_mem p hq)))
  exact hsum r.radial hpoint

theorem star_zero_on_tail {r : Row} (h : r.check = true) {t s v : ℝ}
    (ht : (ownerLower : ℝ) ≤ t) (hv : v ≤ (r.high : ℝ))
    (htriangle : |t - s| ≤ v) : capMass r.linear r.quadratic t s (v ^ 2) = 0 := by
  have he : (r.high : ℝ) ≤ DiskCovering.N27.Lower.Classification.OneDeepMass.eccentricity := by
    rw [← DiskCovering.N27.Lower.Classification.OneDeepPriceData.eccentricity_cast]
    exact_mod_cast (r.check_sound h).2.2.1
  have hts := (abs_le.mp htriangle).2
  apply capMass_zero
  linarith [ownerLower_gt_two_add_eccentricity]

theorem Certificate.joint_full {r : Row} {c : Certificate}
    (h : c.check r = true) {m : ℕ}
    (hm : m = 1 ∨ (m = 2 ∧ r.doubles ≠ 0))
    {o t s v : ℝ} (ho : Contains ownerBox o) (ht : (shellLower : ℝ) ≤ t)
    (hv : (r.low : ℝ) ≤ v ∧ v ≤ (r.high : ℝ)) (hs : 0 < s)
    (htriangle : |t - s| ≤ v) (hrods : o ≤ t + 2) :
    jointValue r m o t s v < (limit r m : ℝ) := by
  by_cases hfinite : t ≤ (ownerLower : ℝ)
  · exact c.joint_sound h hm ho ⟨ht, hfinite⟩ hv hs htriangle hrods
  have htail : (ownerLower : ℝ) ≤ t := (lt_of_not_ge hfinite).le
  have hr := c.row_sound h
  have hrow := r.check_sound hr
  obtain ⟨hlow, horder, hhigh, hc, hdensity, houter, hstar,
    hm1, hm1u, hm2, hm2u, hcount, howners, hmass, hbudget⟩ := hrow
  have hv0 : 0 ≤ v := (by exact_mod_cast hlow : (0 : ℝ) ≤ r.low).trans hv.1
  have he : v ≤ DiskCovering.N27.Lower.Classification.OneDeepMass.eccentricity := by
    apply hv.2.trans
    rw [← DiskCovering.N27.Lower.Classification.OneDeepPriceData.eccentricity_cast]
    exact_mod_cast hhigh
  let comparisonS : ℝ := ownerLower - v
  have hs' : 0 < comparisonS := by
    dsimp [comparisonS]
    linarith [ownerLower_gt_two_add_eccentricity]
  have htriangle' : |(ownerLower : ℝ) - comparisonS| ≤ v := by
    simp only [comparisonS, sub_sub_cancel, abs_of_nonneg hv0, le_refl]
  have hpoint := c.joint_sound h hm ho
    (show Contains shellBox (ownerLower : ℝ) from
      ⟨by norm_num [shellBox, shellLower, ownerLower, outerRadius, DiskCovering.N27.Lower.Classification.OneDeepPriceData.upper,
        upperRadiusQ], le_rfl⟩) hv hs' htriangle'
    (show o ≤ (ownerLower : ℝ) + 2 by
      have hq : (outerRadius : ℝ) ≤ (ownerLower : ℝ) + 2 := by
        norm_num [outerRadius, ownerLower, DiskCovering.N27.Lower.Classification.OneDeepPriceData.upper, upperRadiusQ]
      exact ho.2.trans hq)
  have hz := star_zero_on_tail hr htail hv.2 htriangle
  have hz' := star_zero_on_tail hr le_rfl hv.2 htriangle'
  have hmUpper : (mix r m : ℝ) ≤ 1 := by
    rcases hm with rfl | ⟨rfl, hd⟩
    · simpa only [mix, ite_true] using
        (show (r.mixSingle : ℝ) ≤ 1 by exact_mod_cast hm1u)
    · simpa only [mix, show ¬ (2 : ℕ) = 1 by decide, ite_false] using
        (show (r.mixDouble : ℝ) ≤ 1 by exact_mod_cast hm2u)
  have hendpoint := mul_le_mul_of_nonneg_left (endpoint_tail ho htail)
    (sub_nonneg.mpr hmUpper)
  have hradial := radial_tail hr htail
  have htotal : jointValue r m o t s v ≤ jointValue r m o ownerLower comparisonS v := by
    unfold jointValue
    rw [hz, hz', mul_zero]
    linarith
  exact htotal.trans_lt hpoint

end DiskCovering.N27.Lower.Classification.OneDeepPriceChecker

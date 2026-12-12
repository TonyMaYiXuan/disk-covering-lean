module

public import DiskCovering.N27.Lower.Classification.OneDeepPriceTail

@[expose] public section

open DiskCovering.N27.Root (upperRadiusQ)

/-! Analytic metadata independent of a shell count or a final budget.
These are exactly the hypotheses needed by the shared full-domain point
prices.  Parent-specific counts and strict total budgets remain in their
finite consumers. -/
namespace DiskCovering.N27.Lower.Classification.OneDeepPriceData
open DiskCovering.Geometry.Circle.HarmonicCircleMass

def Row.analyticCheck (r : Row) : Bool :=
  decide (0 ≤ r.low ∧ r.low ≤ r.high ∧ r.high ≤ eccentricity ∧
    0 < r.quadratic ∧ 0 < r.densityMargin ∧ 0 ≤ r.outer ∧ 0 ≤ r.star) &&
  r.radial.all (fun z => decide (1 + eccentricity < z.1 ∧ z.1 ≤ 17 / 5 ∧ 0 ≤ z.2))

theorem Row.analytic_sound {r : Row} (h : r.analyticCheck = true) :
    0 ≤ r.low ∧ r.low ≤ r.high ∧ r.high ≤ eccentricity ∧
      0 < r.quadratic ∧ 0 < r.densityMargin ∧ 0 ≤ r.outer ∧ 0 ≤ r.star :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

theorem Row.analytic_of_check {r : Row} (h : r.check = true) : r.analyticCheck = true := by
  obtain ⟨hl, hlh, he, hc, hd, hp, hs, hm1, hm1u, hm2, hm2u,
    hcount, howners, hmass, hcost⟩ := r.check_sound h
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hl, hlh, he, hc, hd, hp, hs⟩,
    (Bool.and_eq_true_iff.mp h).2⟩

theorem Row.analytic_radial_sound {r : Row} (h : r.analyticCheck = true)
    (p : ℚ × ℚ) (hp : p ∈ r.radial) :
    1 + eccentricity < p.1 ∧ p.1 ≤ 17 / 5 ∧ 0 ≤ p.2 :=
  of_decide_eq_true ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2) p hp)

theorem Row.analytic_density {r : Row} (h : r.analyticCheck = true) :
    0 < densityMinimum r.linear r.quadratic r.high := by
  rw [← r.densityMargin_cast]
  exact_mod_cast (r.analytic_sound h).2.2.2.2.1

theorem Row.analytic_totalMass_pos {r : Row} (h : r.analyticCheck = true) :
    (0 : ℝ) < r.totalMass := by
  have hradial : (0 : ℚ) ≤ r.radialMass := by
    have hlist (ps : List (ℚ × ℚ)) (hp : ∀ p ∈ ps, 0 ≤ p.2) :
        0 ≤ (ps.map Prod.snd).sum := by
      induction ps with
      | nil => simp
      | cons p ps ih =>
        exact add_nonneg (hp p List.mem_cons_self)
          (ih (fun q hq => hp q (List.mem_cons_of_mem p hq)))
    exact hlist r.radial (fun p hp => (r.analytic_radial_sound h p hp).2.2)
  obtain ⟨hl, horder, hhigh, hc, hd, hp, hs⟩ := r.analytic_sound h
  have hmass : (0 : ℚ) < r.totalMass := by unfold Row.totalMass; linarith
  exact_mod_cast hmass

end DiskCovering.N27.Lower.Classification.OneDeepPriceData

namespace DiskCovering.N27.Lower.Classification.OneDeepPriceChecker
open DiskCovering.Exact.Interval DiskCovering.N27.Lower.Classification.OneDeepPriceData DiskCovering.N27.Lower.Classification.OneDeepMass DiskCovering.Geometry.Circle.HarmonicCircleMass

theorem radial_tail_analytic {r : Row} (h : r.analyticCheck = true) {t : ℝ}
    (ht : (ownerLower : ℝ) ≤ t) : radialValue r.radial t ≤ radialValue r.radial ownerLower := by
  have hpoint (p : ℚ × ℚ) (hp : p ∈ r.radial) :
      (p.2 : ℝ) * beta p.1 t ≤ (p.2 : ℝ) * beta p.1 ownerLower := by
    obtain ⟨hl, hu, hw⟩ := r.analytic_radial_sound h p hp
    have hlR : (1 : ℝ) + DiskCovering.N27.Lower.Classification.OneDeepMass.eccentricity < p.1 := by
      rw [← DiskCovering.N27.Lower.Classification.OneDeepPriceData.eccentricity_cast]
      exact_mod_cast hl
    exact mul_le_mul_of_nonneg_left
      (beta_tail (by linarith [DiskCovering.N27.Lower.Classification.OneDeepMass.eccentricity_pos])
        (by simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hu) ht)
      (by exact_mod_cast hw)
  have hsum (rs : List (ℚ × ℚ))
      (hp : ∀ p ∈ rs, (p.2 : ℝ) * beta p.1 t ≤ (p.2 : ℝ) * beta p.1 ownerLower) :
      radialValue rs t ≤ radialValue rs ownerLower := by
    induction rs with
    | nil => simp [radialValue]
    | cons p ps ih =>
      exact add_le_add (hp p (List.mem_cons_self))
        (ih (fun q hq => hp q (List.mem_cons_of_mem p hq)))
  exact hsum r.radial hpoint

theorem star_zero_analytic {r : Row} (h : r.analyticCheck = true) {t s v : ℝ}
    (ht : (ownerLower : ℝ) ≤ t) (hv : v ≤ (r.high : ℝ))
    (htriangle : |t - s| ≤ v) : capMass r.linear r.quadratic t s (v ^ 2) = 0 := by
  have he : (r.high : ℝ) ≤ DiskCovering.N27.Lower.Classification.OneDeepMass.eccentricity := by
    rw [← DiskCovering.N27.Lower.Classification.OneDeepPriceData.eccentricity_cast]
    exact_mod_cast (r.analytic_sound h).2.2.1
  have hts := (abs_le.mp htriangle).2
  apply capMass_zero
  linarith [ownerLower_gt_two_add_eccentricity]

theorem JointTree.full (tree : JointTree) {r : Row}
    {stars : Array DiskCovering.N27.Lower.Classification.OneDeepStarChecker.Certificate} {m : ℕ}
    (hr : r.analyticCheck = true)
    (hstars : ∀ i (hi : i < stars.size), (stars[i]).check r = true)
    (h : tree.check r stars m ownerBox shellBox = true)
    (hmix : (mix r m : ℝ) ≤ 1)
    {o t s v : ℝ} (ho : Contains ownerBox o) (ht : (shellLower : ℝ) ≤ t)
    (hv : (r.low : ℝ) ≤ v ∧ v ≤ (r.high : ℝ)) (hs : 0 < s)
    (htriangle : |t - s| ≤ v) (hrods : o ≤ t + 2) :
    jointValue r m o t s v < (limit r m : ℝ) := by
  by_cases hfinite : t ≤ (ownerLower : ℝ)
  · exact tree.sound hstars h ho ⟨ht, hfinite⟩ hv hs htriangle hrods
  have htail : (ownerLower : ℝ) ≤ t := (lt_of_not_ge hfinite).le
  obtain ⟨hlow, horder, hhigh, hc, hdensity, houter, hstar⟩ := r.analytic_sound hr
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
  have hpoint := tree.sound hstars h ho
    (show Contains shellBox (ownerLower : ℝ) from
      ⟨by norm_num [shellBox, shellLower, ownerLower, outerRadius, DiskCovering.N27.Lower.Classification.OneDeepPriceData.upper,
        upperRadiusQ], le_rfl⟩) hv hs' htriangle'
    (show o ≤ (ownerLower : ℝ) + 2 by
      have hq : (outerRadius : ℝ) ≤ (ownerLower : ℝ) + 2 := by
        norm_num [outerRadius, ownerLower, DiskCovering.N27.Lower.Classification.OneDeepPriceData.upper, upperRadiusQ]
      exact ho.2.trans hq)
  have hz := star_zero_analytic hr htail hv.2 htriangle
  have hz' := star_zero_analytic hr le_rfl hv.2 htriangle'
  have hendpoint := mul_le_mul_of_nonneg_left (endpoint_tail ho htail)
    (sub_nonneg.mpr hmix)
  have hradial := radial_tail_analytic hr htail
  have htotal : jointValue r m o t s v ≤ jointValue r m o ownerLower comparisonS v := by
    unfold jointValue
    rw [hz, hz', mul_zero]
    linarith
  exact htotal.trans_lt hpoint

end DiskCovering.N27.Lower.Classification.OneDeepPriceChecker

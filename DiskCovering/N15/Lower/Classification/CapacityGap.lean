module

public import DiskCovering.N15.Lower.Classification.CapacityMonotonicity
meta import DiskCovering.N15.Lower.Classification.CapacityMonotonicity

@[expose] public section

/-!
A derivative-free proof of the merged-owner correction used by N15.
For T>2 the relevant sine difference is strictly smaller than 1/4.
The one polynomial positivity check is

  T^3 - 19*T + 34
    = (T-2)^3 + 6*((T-2)-7/12)^2 + 47/24 > 0.

This proves the required 1/12-turn correction on the complete physical
interval.  It does not use a sampled maximum or a restriction T<3.
-/

namespace DiskCovering.N15.Lower.Classification

private theorem quarter_lt_sin_pi_div_twelve :
    (1 / 4 : ℝ) < Real.sin (Real.pi / 12) := by
  have hc : Exact.Interval.RationalTrig.checkSinTurn (1 / 24)
      (258819045102 / 10^12) (258819045103 / 10^12) = true := by
    native_decide
  have hs := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ hc).1
  have he : 2 * Real.pi * ((1 / 24 : ℚ) : ℝ) = Real.pi / 12 := by
    norm_num; ring
  rw [he] at hs
  exact lt_of_lt_of_le (by norm_num) hs

theorem merged_gap_polynomial_pos {T : ℝ} (hT : 2 < T) :
    0 < T ^ 3 - 19 * T + 34 := by
  have hc : 0 < (T - 2) ^ 3 := pow_pos (sub_pos.mpr hT) 3
  have hs := sq_nonneg ((T - 2) - 7 / 12)
  have he : T ^ 3 - 19 * T + 34 =
      (T - 2) ^ 3 + 6 * ((T - 2) - 7 / 12) ^ 2 + 47 / 24 := by ring
  rw [he]
  nlinarith

/-- The trigonometric part is proved for all real T>2. -/
theorem arcsin_merged_gap {T : ℝ} (hT : 2 < T) :
    0 ≤ Real.arcsin (2 / T) - Real.arcsin (1 / (T - 1)) ∧
      Real.arcsin (2 / T) - Real.arcsin (1 / (T - 1)) < Real.pi / 12 := by
  let x := 1 / (T - 1)
  let y := 2 / T
  let dx := Real.sqrt (1 - x ^ 2)
  let dy := Real.sqrt (1 - y ^ 2)
  have hT0 : 0 < T := by linarith
  have hTm : 0 < T - 1 := by linarith
  have hx0 : 0 < x := div_pos (by norm_num) hTm
  have hy0 : 0 < y := div_pos (by norm_num) hT0
  have hx1 : x < 1 := by
    apply (div_lt_iff₀ hTm).mpr
    linarith
  have hy1 : y < 1 := by
    apply (div_lt_iff₀ hT0).mpr
    linarith
  have hxy : x ≤ y := by
    apply (div_le_div_iff₀ hTm hT0).mpr
    linarith
  have hdx0 : 0 ≤ dx := Real.sqrt_nonneg _
  have hdy0 : 0 < dy := by
    apply Real.sqrt_pos.mpr
    nlinarith
  have hdx2 : dx ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith)
  have hdy2 : dy ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by nlinarith)
  have hpoly := merged_gap_polynomial_pos hT
  have hden : 0 < T ^ 2 * (T - 1) ^ 2 :=
    mul_pos (pow_pos hT0 2) (pow_pos hTm 2)
  have hidentity : dy ^ 2 - 16 * (y - x) ^ 2 =
      (T - 2) * (T ^ 3 - 19 * T + 34) / (T ^ 2 * (T - 1) ^ 2) := by
    rw [hdy2]
    dsimp [x, y]
    field_simp [ne_of_gt hT0, ne_of_gt hTm]
    ring
  have hquadratic : 0 < dy ^ 2 - 16 * (y - x) ^ 2 := by
    rw [hidentity]
    exact div_pos (mul_pos (sub_pos.mpr hT) hpoly) hden
  have hdelta : 4 * (y - x) < dy := by
    apply (sq_lt_sq₀ (by linarith : 0 ≤ 4 * (y - x)) hdy0.le).mp
    nlinarith
  have hprod0 : 0 ≤ 1 - x * y := by
    have hp : x * y ≤ 1 * 1 := mul_le_mul hx1.le hy1.le hy0.le (by norm_num)
    nlinarith
  have hprod : dx * dy ≤ 1 - x * y := by
    apply (sq_le_sq₀ (mul_nonneg hdx0 hdy0.le) hprod0).mp
    have he : (dx * dy) ^ 2 = (1 - x ^ 2) * (1 - y ^ 2) := by
      rw [mul_pow, hdx2, hdy2]
    rw [he]
    nlinarith [sq_nonneg (x - y)]
  have hsin : Real.sin (Real.arcsin y - Real.arcsin x) = y * dx - dy * x := by
    rw [Real.sin_sub, Real.sin_arcsin (by linarith : -1 ≤ y) hy1.le,
      Real.sin_arcsin (by linarith : -1 ≤ x) hx1.le, Real.cos_arcsin,
      Real.cos_arcsin]
  have hsproduct : Real.sin (Real.arcsin y - Real.arcsin x) * dy ≤ y - x := by
    rw [hsin]
    have hp := mul_le_mul_of_nonneg_left hprod hy0.le
    have hxe := congrArg (fun z : ℝ => x * z) hdy2
    nlinarith
  have hsinquarter : Real.sin (Real.arcsin y - Real.arcsin x) < 1 / 4 := by
    apply (mul_lt_mul_iff_left₀ hdy0).mp
    nlinarith
  have hgap0 : 0 ≤ Real.arcsin y - Real.arcsin x :=
    sub_nonneg.mpr (Real.arcsin_le_arcsin hxy)
  have hxasin : 0 ≤ Real.arcsin x := Real.arcsin_nonneg.mpr hx0.le
  have hgappi : Real.arcsin y - Real.arcsin x ≤ Real.pi / 2 := by
    linarith [Real.arcsin_le_pi_div_two y]
  refine ⟨hgap0, ?_⟩
  by_contra! hn
  have hm := Real.monotoneOn_sin
    (show Real.pi / 12 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
    (show Real.arcsin y - Real.arcsin x ∈
      Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [Real.pi_pos], hgappi⟩) hn
  linarith [quarter_lt_sin_pi_div_twelve]

theorem mergedCapacity_gap {a : ℝ} (ha : PhysicalResponsibility a) :
    0 ≤ mergedCapacity a - singleCapacity a ∧
      mergedCapacity a - singleCapacity a < 1 / 12 := by
  have ht := two_radiusMajorant_lt_supportingRadius ha
  have hU0 := radiusMajorant_pos
  have hT : 2 < supportingRadius a / radiusMajorant :=
    (lt_div_iff₀ hU0).mpr (by nlinarith)
  have htm : supportingRadius a - radiusMajorant ≠ 0 := by linarith
  have ht0 : supportingRadius a ≠ 0 := by linarith
  have hx : 1 / (supportingRadius a / radiusMajorant - 1) =
      radiusMajorant / (supportingRadius a - radiusMajorant) := by
    have hden : supportingRadius a / radiusMajorant - 1 =
        (supportingRadius a - radiusMajorant) / radiusMajorant := by
      field_simp [ne_of_gt hU0]
    rw [hden]
    field_simp [ne_of_gt hU0, htm]
  have hy : 2 / (supportingRadius a / radiusMajorant) =
      2 * radiusMajorant / supportingRadius a := by
    field_simp [ne_of_gt hU0, ht0]
  have hg := arcsin_merged_gap hT
  rw [hx, hy] at hg
  have he : mergedCapacity a - singleCapacity a =
      (Real.arcsin (2 * radiusMajorant / supportingRadius a) -
        Real.arcsin (radiusMajorant / (supportingRadius a - radiusMajorant))) /
        Real.pi := by
    unfold mergedCapacity singleCapacity
    ring
  rw [he]
  constructor
  · exact div_nonneg hg.1 Real.pi_pos.le
  · apply (div_lt_iff₀ Real.pi_pos).mpr
    nlinarith [hg.2]

end DiskCovering.N15.Lower.Classification

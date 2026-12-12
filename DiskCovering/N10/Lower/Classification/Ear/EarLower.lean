module

public import DiskCovering.N10.Lower.Classification.ScalarGates
public import DiskCovering.N10.Lower.Energy.FiniteEarArea

@[expose] public section

/-!
Actual finite exclusions for one, two, three and four ears, using the same
N10.radius and the exact ScalarGates. One ear uses its sharp negative-slope
tangent. Two through four ears use one globally valid positive-slope tangent
at 13/40, which proves G(u) < 1/10 throughout [0,asin(radius)].

The input in each exclusion is actual `EarData`/`EarGeometry`, with no area
premise or additional scalar assumption. The arbitrary-cover extraction and
classification are not asserted by these finite branch theorems.
-/

namespace DiskCovering.N10.Lower.Classification.Ear.EarLower
open Root (radius radius_coarse_bounds)

open DiskCovering.N10.Lower.Classification.ScalarGates DiskCovering.N10.Lower.Energy.FiniteEarArea
noncomputable section

private theorem radius_nonneg : 0 ≤ radius := by linarith [radius_coarse_bounds.1]

theorem segment_at_radius :
    DiskCovering.Geometry.Wheel.WheelArcCalculus.segment (Real.arcsin radius) =
      a - radius * Real.sqrt (1 - radius ^ 2) := by
  unfold DiskCovering.Geometry.Wheel.WheelArcCalculus.segment
  rw [Real.sin_arcsin (by linarith [radius_coarse_bounds.1] : -1 ≤ radius)
    (by linarith [radius_coarse_bounds.2] : radius ≤ 1), Real.cos_arcsin]
  rfl

/-- The single rational tangent certificate gives a genuine global analytic
envelope, including both endpoints and the zero-square-root endpoint. -/
theorem arcArea_lt_tenth {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) (Real.arcsin radius)) :
    DiskCovering.Geometry.Wheel.DirectArcArea.arcArea radius u < 1 / 10 := by
  have ha : arcAnchor ∈ Set.Ioo (0 : ℝ) (Real.arcsin radius) := by
    constructor
    · norm_num [arcAnchor]
    · have h := arc_anchor_below_asin_radius
      change 0 < Real.arcsin radius - arcAnchor at h
      linarith
  have hs : 0 ≤ DiskCovering.Geometry.Wheel.DirectArcArea.arcAreaFirst radius arcAnchor := by
    change 0 ≤ arcAnchorDerivative
    exact arc_anchor_derivative_positive.le
  have ht := DiskCovering.Geometry.Wheel.DirectArcArea.arcArea_le_of_positive_tangent_endpoint
    radius_nonneg radius_coarse_bounds.2.le ha hs (le_refl
      (DiskCovering.Geometry.Wheel.DirectArcArea.arcArea radius arcAnchor +
        DiskCovering.Geometry.Wheel.DirectArcArea.arcAreaFirst radius arcAnchor * (Real.arcsin radius - arcAnchor))) hu
  have hg := arc_uniform_envelope_below_tenth
  change 0 < (1 / 10 - DiskCovering.Geometry.Wheel.DirectArcArea.arcArea radius arcAnchor) -
    DiskCovering.Geometry.Wheel.DirectArcArea.arcAreaFirst radius arcAnchor * (Real.arcsin radius - arcAnchor) at hg
  linarith

theorem arcArea_le_tenth (u : ℝ)
    (hu : u ∈ Set.Icc (0 : ℝ) (Real.arcsin radius)) :
    DiskCovering.Geometry.Wheel.DirectArcArea.arcArea radius u ≤ 1 / 10 := (arcArea_lt_tenth hu).le

theorem one_ear_impossible (D : EarData 8) :
    ¬ EarGeometry D (by norm_num : 0 < 8) radius 1 := by
  intro G
  have ha : meanArcOne ∈ Set.Ioo (0 : ℝ) (Real.arcsin radius) := by
    refine ⟨earOne_mean_arc_positive, ?_⟩
    have h := earOne_mean_arc_below_asin_radius
    change 0 < Real.arcsin radius - meanArcOne at h
    linarith
  have hs : DiskCovering.Geometry.Wheel.DirectArcArea.arcAreaFirst radius meanArcOne ≤ 0 := by
    change arcEnvelopeDerivativeOne ≤ 0
    linarith [earOne_arc_envelope_derivative_negative]
  have hbase : ((8 : ℕ) : ℝ) * meanArcOne ≤
      Real.pi - ((1 : ℕ) : ℝ) * Real.arcsin radius := by
    norm_num [meanArcOne, a]
    linarith
  have ht := totalArea_le_tangent (by norm_num : 4 ≤ 8)
    radius_nonneg radius_coarse_bounds.2.le G ha hs hbase
  have harea : D.totalArea (by norm_num : 0 < 8) ≤ earAreaOne := by
    convert ht using 1
    norm_num [earAreaOne, arcEnvelopeOne, DiskCovering.Geometry.Basic.PentagonArea.areaBound,
      DiskCovering.Geometry.Wheel.DirectArcArea.arcArea, segment_at_radius]
  have hlower := pi_le_totalArea G
  have hdeficit := earOne_area_deficit
  linarith

theorem two_ears_impossible (D : EarData 7) :
    ¬ EarGeometry D (by norm_num : 0 < 7) radius 2 := by
  intro G
  have ht := totalArea_le_uniform (by norm_num : 4 ≤ 7) radius_nonneg
    (by linarith [radius_coarse_bounds.2] : radius ≤ 1) G arcArea_le_tenth
  have harea : D.totalArea (by norm_num : 0 < 7) ≤ coarseEarAreaTwo := by
    convert ht using 1
    norm_num [coarseEarAreaTwo, DiskCovering.Geometry.Basic.PentagonArea.areaBound, segment_at_radius]
  have hlower := pi_le_totalArea G
  have hdeficit := ear2_coarse_area_deficit
  linarith

theorem three_ears_impossible (D : EarData 6) :
    ¬ EarGeometry D (by norm_num : 0 < 6) radius 3 := by
  intro G
  have ht := totalArea_le_uniform (by norm_num : 4 ≤ 6) radius_nonneg
    (by linarith [radius_coarse_bounds.2] : radius ≤ 1) G arcArea_le_tenth
  have harea : D.totalArea (by norm_num : 0 < 6) ≤ coarseEarAreaThree := by
    convert ht using 1
    norm_num [coarseEarAreaThree, DiskCovering.Geometry.Basic.PentagonArea.areaBound, segment_at_radius]
  have hlower := pi_le_totalArea G
  have hdeficit := ear3_coarse_area_deficit
  linarith

theorem four_ears_impossible (D : EarData 5) :
    ¬ EarGeometry D (by norm_num : 0 < 5) radius 4 := by
  intro G
  have ht := totalArea_le_uniform (by norm_num : 4 ≤ 5) radius_nonneg
    (by linarith [radius_coarse_bounds.2] : radius ≤ 1) G arcArea_le_tenth
  have harea : D.totalArea (by norm_num : 0 < 5) ≤ coarseEarAreaFour := by
    convert ht using 1
    norm_num [coarseEarAreaFour, DiskCovering.Geometry.Basic.PentagonArea.areaBound, segment_at_radius]
  have hlower := pi_le_totalArea G
  have hdeficit := ear4_coarse_area_deficit
  linarith

end
end DiskCovering.N10.Lower.Classification.Ear.EarLower

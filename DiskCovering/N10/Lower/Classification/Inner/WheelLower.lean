module

public import DiskCovering.N10.Root.ExactRoot
public import DiskCovering.Geometry.Wheel.FiniteWheelArea

@[expose] public section

/-! The actual nine-sided wheel exclusion; extraction from a covering is separate. -/

namespace DiskCovering.N10.Lower.Classification.Inner
open Root (lower radius radius_coarse_bounds radius_isolated radius_ring_relation)
noncomputable section

theorem radius_above_wheel_threshold : (789 : ℝ) / 2000 < radius := by
  have hl : (789 : ℝ) / 2000 < lower := by norm_num [lower]
  exact hl.trans radius_isolated.1

theorem wheelGeometry_impossible (D : Geometry.Wheel.FiniteWheelArea.WheelData 9) :
    ¬ Geometry.Wheel.FiniteWheelArea.WheelGeometry D (by norm_num : 0 < 9) radius := fun G =>
  Geometry.Wheel.FiniteWheelArea.no_strict_regular_wheel (by norm_num) radius_above_wheel_threshold.le
    radius_coarse_bounds.2 radius_ring_relation G

end
end DiskCovering.N10.Lower.Classification.Inner

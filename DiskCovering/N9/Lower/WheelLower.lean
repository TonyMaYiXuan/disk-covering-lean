module

public import DiskCovering.N9.Root.ExactRoot
public import DiskCovering.Geometry.Wheel.FiniteWheelArea

@[expose] public section

/-!

Actual 9-disk wheel-class specialization. There is no scalar premise:
all radius/angle/price hypotheses are discharged from the same exact root.
The actual-cover extraction is supplied by RadialWheelTransport and consumed
in Lower/Bound. This module remains the finite wheel specialization; the
canonical public theorem is assembled through Completion.
-/

namespace DiskCovering.N9
noncomputable section

theorem radius_above_wheel_threshold : (789 : ℝ) / 2000 < radius := by
  have hl : (789 : ℝ) / 2000 < lower := by norm_num [lower]
  exact hl.trans radius_isolated.1

/-- No actual 8-sided strictly covered wheel can satisfy the explicit local
geometric facts. This is a class exclusion, not a global covering theorem. -/
theorem wheelGeometry_impossible (D : FiniteWheelArea.WheelData 8) :
    ¬ FiniteWheelArea.WheelGeometry D (by norm_num : 0 < 8) radius := fun G =>
  FiniteWheelArea.no_strict_regular_wheel (by norm_num) radius_above_wheel_threshold.le
    radius_coarse_bounds.2 radius_ring_relation G

theorem no_strict_wheel_geometry :
    ¬ ∃ D : FiniteWheelArea.WheelData 8,
      FiniteWheelArea.WheelGeometry D (by norm_num : 0 < 8) radius := by
  rintro ⟨D, hD⟩
  exact wheelGeometry_impossible D hD

end
end DiskCovering.N9

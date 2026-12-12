module

public import DiskCovering.N15.Root.Chosen

@[expose] public section

namespace DiskCovering.N15.Root

noncomputable def rootRadius (z : Root.Vector) : ℝ := Real.sqrt (z 76)

@[simp] theorem rootRadius_nonneg (z : Root.Vector) : 0 ≤ rootRadius z :=
  Real.sqrt_nonneg _

theorem rootRadius_pos (z : Root.Vector) (hz : Root.RootSpec z) :
    0 < rootRadius z :=
  Real.sqrt_pos.mpr (Root.squaredRadius_pos z hz.2)

theorem rootRadius_sq (z : Root.Vector) (hz : Root.RootSpec z) :
    rootRadius z ^ 2 = z 76 :=
  Real.sq_sqrt (Root.squaredRadius_pos z hz.2).le

theorem rootRadius_sq_lt_one (z : Root.Vector) (hz : Root.RootSpec z) :
    rootRadius z ^ 2 < 1 := by
  rw [rootRadius_sq z hz]
  apply lt_of_le_of_lt (hz.2 76).2
  norm_num [Root.tightBox, Root.box, Root.midpoint, Root.centerNumerators,
    Root.centerDenominator, List.getD]

/-- Public radius: the positive square root of coordinate 76 of the actual
unique 148-dimensional root. -/
noncomputable def radius : ℝ := rootRadius Root.rootPoint

theorem radius_pos : 0 < radius := rootRadius_pos _ Root.rootPoint_spec

theorem radius_nonneg : 0 ≤ radius := radius_pos.le

theorem radius_sq : radius ^ 2 = Root.rootPoint 76 :=
  rootRadius_sq _ Root.rootPoint_spec

theorem radius_sq_lt_one : radius ^ 2 < 1 :=
  rootRadius_sq_lt_one _ Root.rootPoint_spec

end DiskCovering.N15.Root

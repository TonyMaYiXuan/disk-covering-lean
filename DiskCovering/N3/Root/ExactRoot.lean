module

public import DiskCovering.Geometry.Basic.Plane

namespace DiskCovering.N3.Root

/-- The exact radius of the three-disk covering. -/
@[expose] public noncomputable def radius : ℝ := Real.sqrt 3 / 2

/-- The exact formula for the optimal radius. -/
public theorem radius_eq_def : radius = Real.sqrt 3 / 2 := rfl

section

public theorem sqrt_three_sq : (Real.sqrt 3) ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num)

public theorem radius_sq : radius ^ 2 = 3 / 4 := by
  unfold radius
  nlinarith only [sqrt_three_sq]

end

end DiskCovering.N3.Root

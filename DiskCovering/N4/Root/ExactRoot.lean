module

public import DiskCovering.Geometry.Basic.Plane

namespace DiskCovering.N4.Root

/-- The exact radius of the four-disk covering. -/
@[expose] public noncomputable def radius : ℝ := Real.sqrt 2 / 2

/-- The exact formula for the optimal radius. -/
public theorem radius_eq_def : radius = 1 / Real.sqrt 2 := by
  unfold radius
  have h : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

section

theorem sqrt_two_sq : (Real.sqrt 2) ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

public theorem radius_sq : radius ^ 2 = 1 / 2 := by
  unfold radius
  nlinarith only [sqrt_two_sq]

end

end DiskCovering.N4.Root

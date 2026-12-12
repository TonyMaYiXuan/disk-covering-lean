module

public import DiskCovering.Geometry.Basic.Plane

@[expose] public section

namespace DiskCovering.N19.Root
noncomputable section

def radius : ℝ := Real.sqrt (1/13)
def inverseRadius : ℝ := Real.sqrt 13

theorem radius_pos : 0 < radius := Real.sqrt_pos.2 (by norm_num)

theorem radius_sq : radius^2 = 1/13 := Real.sq_sqrt (by norm_num)

theorem radius_equation : 13*radius^2-1 = 0 := by rw [radius_sq]; norm_num

theorem radius_unique {r : ℝ} (hr : 0 ≤ r) (he : 13*r^2-1 = 0) : r = radius := by
  have hp := radius_pos
  have hs := radius_sq
  nlinarith

theorem inverse_radius_sq : inverseRadius^2 = 13 := Real.sq_sqrt (by norm_num)

theorem radius_eq_def : radius = 1 / Real.sqrt 13 := by
  symm
  apply radius_unique (by positivity)
  have hs := inverse_radius_sq
  change (Real.sqrt 13)^2 = 13 at hs
  have hp : 0 < Real.sqrt 13 := Real.sqrt_pos.2 (by norm_num)
  field_simp [ne_of_gt hp]
  nlinarith

end
end DiskCovering.N19.Root

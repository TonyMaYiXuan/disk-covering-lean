module

public import DiskCovering.N25.Configuration
import DiskCovering.N25.Root.ExactRoot

namespace DiskCovering.N25
open Root (radius_mul_scale radius_pos radius_sq sqrt_six_mul_sqrt_three sqrt_six_sq sqrt_three_sq)

/-- The optimal radius for 25 disks is strictly positive. -/
public theorem radius_pos : 0 < radius := Root.radius_pos

/-- The radius written as the reciprocal of the construction's scale. -/
public theorem radius_eq : radius = 1 / Real.sqrt (9 + 6 * Real.sqrt 2) := by
  have scale_sq : (Real.sqrt 6 + Real.sqrt 3) ^ 2 = 9 + 6 * Real.sqrt 2 := by
    nlinarith only [sqrt_six_sq, sqrt_three_sq, sqrt_six_mul_sqrt_three]
  rw [← scale_sq, Real.sqrt_sq (by positivity)]
  exact (eq_div_iff (by positivity : Real.sqrt 6 + Real.sqrt 3 ≠ 0)).2 radius_mul_scale

/-- Closed decimal bounds for the exact radius. -/
public theorem radius_bounds : 0.23914631173810026822 ≤ radius ∧
    radius ≤ 0.23914631173810026823 := by
  let sqrtLo : ℝ := 1.41421356237309504880168872420969807856967187537694
  let sqrtHi : ℝ := 1.41421356237309504880168872420969807856967187537695
  have sqrt_lower : sqrtLo ≤ Real.sqrt 2 :=
    Real.le_sqrt_of_sq_le (by norm_num [sqrtLo])
  have sqrt_upper : Real.sqrt 2 ≤ sqrtHi :=
    (Real.sqrt_le_left (by norm_num [sqrtHi])).2 (by norm_num [sqrtHi])
  constructor
  · apply (sq_le_sq₀ (by norm_num) radius_pos.le).mp
    rw [radius_sq]
    calc
      (0.23914631173810026822 : ℝ)^2 ≤ 1 - 2 * sqrtHi / 3 := by
        norm_num [sqrtHi]
      _ ≤ 1 - 2 * Real.sqrt 2 / 3 := by
        exact sub_le_sub_left
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sqrt_upper (by norm_num))
            (by norm_num)) 1
  · apply (sq_le_sq₀ radius_pos.le (by norm_num)).mp
    rw [radius_sq]
    calc
      1 - 2 * Real.sqrt 2 / 3 ≤ 1 - 2 * sqrtLo / 3 := by
        exact sub_le_sub_left
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sqrt_lower (by norm_num))
            (by norm_num)) 1
      _ ≤ (0.23914631173810026823 : ℝ)^2 := by
        norm_num [sqrtLo]

end DiskCovering.N25

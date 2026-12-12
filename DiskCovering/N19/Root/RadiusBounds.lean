module

public import DiskCovering.N19.Configuration
import Mathlib.Tactic.NormNum

namespace DiskCovering.N19
open Root (radius_eq_def radius_sq)

/-- Positivity of the optimal radius for 19 disks. -/
public theorem radius_pos : 0 < radius := Root.radius_pos

public theorem radius_eq : radius = 1 / Real.sqrt 13 := radius_eq_def

/-- Closed bounds for the optimal radius with the exact atlas endpoints. -/
public theorem radius_bounds :
    0.27735009811261456100 ≤ radius ∧
      radius ≤ 0.27735009811261456101 := by
  constructor
  · apply le_of_lt
    apply (sq_lt_sq₀ (by norm_num) Root.radius_pos.le).mp
    rw [radius_sq]
    norm_num
  · apply le_of_lt
    apply (sq_lt_sq₀ Root.radius_pos.le (by norm_num)).mp
    rw [radius_sq]
    norm_num

end DiskCovering.N19

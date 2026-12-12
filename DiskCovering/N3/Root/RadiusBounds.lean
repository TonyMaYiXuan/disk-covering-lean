module

public import DiskCovering.N3.Root.ExactRoot
import Mathlib.Tactic.NormNum

namespace DiskCovering.N3
open Root (radius)

public theorem radius_eq : radius = Real.sqrt 3 / 2 := Root.radius_eq_def

/-- Positivity of the optimal radius. -/
public theorem radius_pos : 0 < radius := by
  rw [radius_eq]
  positivity

/-- Closed 20-decimal-place bounds for the optimal radius. -/
public theorem radius_bounds :
    0.86602540378443864676 ≤ radius ∧
      radius ≤ 0.86602540378443864677 := by
  have hr : 0 ≤ radius := by unfold radius; positivity
  constructor
  · apply (sq_le_sq₀ (by norm_num) hr).1
    rw [Root.radius_sq]
    norm_num
  · apply (sq_le_sq₀ hr (by norm_num)).1
    rw [Root.radius_sq]
    norm_num

end DiskCovering.N3

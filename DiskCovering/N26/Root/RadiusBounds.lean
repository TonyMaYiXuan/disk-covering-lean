module

public import DiskCovering.N26.Configuration
import DiskCovering.N26.Root.Refined
public import DiskCovering.N26.Root.Isolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace DiskCovering.N26

public theorem radius_pos : 0 < radius := Root.radius_pos

/-- Closed 20-decimal-place bounds from the refined certified root box. -/
public theorem radius_bounds :
    0.23470009040044823961 ≤ radius ∧
      radius ≤ 0.23470009040044823962 := by
  have hb := abs_le.mp (Root.Tape.coordinates_refined (2 : Fin 3))
  unfold radius Root.radius
  constructor
  · apply Real.le_sqrt_of_sq_le
    have h := hb.1
    norm_num [Root.midpoint, Root.Tape.refinedWidth] at h ⊢
    linarith only [h]
  · apply (Real.sqrt_le_left (by norm_num)).2
    have h := hb.2
    norm_num [Root.midpoint, Root.Tape.refinedWidth] at h ⊢
    linarith only [h]

end DiskCovering.N26

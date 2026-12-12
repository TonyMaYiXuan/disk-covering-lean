module

public import DiskCovering.N9.Root.ExactRoot
import Mathlib.Tactic.NormNum

namespace DiskCovering.N9
open Root (radius radius_coarse_bounds radius_eq_sqrt_two_sub_one radius_equation scalar scalar_strictMonoOn)

/-- Closed bounds for the optimal radius with the exact atlas endpoints. -/
public theorem radius_bounds :
    0.41421356237309504880 ≤ radius ∧
      radius ≤ 0.41421356237309504881 := by
  let lo : ℝ := 0.41421356237309504880
  let hi : ℝ := 0.41421356237309504881
  change lo ≤ radius ∧ radius ≤ hi
  have hr : radius ∈ Set.Icc (1 / 3) (1 / 2) :=
    ⟨radius_coarse_bounds.1.le, radius_coarse_bounds.2.le⟩
  have hl : lo ∈ Set.Icc (1 / 3 : ℝ) (1 / 2) := by norm_num [lo, Set.mem_Icc]
  have hu : hi ∈ Set.Icc (1 / 3 : ℝ) (1 / 2) := by norm_num [hi, Set.mem_Icc]
  have hls : scalar lo < 0 := by norm_num [scalar, lo]
  have hus : 0 < scalar hi := by norm_num [scalar, hi]
  constructor
  · apply le_of_lt
    apply (scalar_strictMonoOn.lt_iff_lt hl hr).1
    simpa only [radius_equation] using hls
  · apply le_of_lt
    apply (scalar_strictMonoOn.lt_iff_lt hr hu).1
    simpa only [radius_equation] using hus

/-- The exact formula for the optimal radius. -/
public theorem radius_eq : radius = Real.sqrt 2 - 1 :=
  radius_eq_sqrt_two_sub_one

/-- The optimal radius is strictly positive. -/
public theorem radius_pos : 0 < radius :=
  (by norm_num : (0 : ℝ) < 1 / 3).trans radius_coarse_bounds.1

end DiskCovering.N9

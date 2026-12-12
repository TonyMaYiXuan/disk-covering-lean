module

public import DiskCovering.N10.Root.ExactRoot
import Mathlib.Tactic.NormNum

namespace DiskCovering.N10
open Root (radius radius_coarse_bounds radius_equation scalar scalar_strictAntiOn)

/-- Closed bounds for the optimal radius with the exact atlas endpoints. -/
public theorem radius_bounds :
    0.39493084363469845756 ≤ radius ∧
      radius ≤ 0.39493084363469845757 := by
  let lo : ℝ := 0.39493084363469845756
  let hi : ℝ := 0.39493084363469845757
  change lo ≤ radius ∧ radius ≤ hi
  have hr : radius ∈ Set.Icc (1 / 3) (1 / 2) :=
    ⟨radius_coarse_bounds.1.le, radius_coarse_bounds.2.le⟩
  have hl : lo ∈ Set.Icc (1 / 3 : ℝ) (1 / 2) := by norm_num [lo, Set.mem_Icc]
  have hu : hi ∈ Set.Icc (1 / 3 : ℝ) (1 / 2) := by norm_num [hi, Set.mem_Icc]
  have hls : 0 < scalar lo := by norm_num [scalar, lo]
  have hus : scalar hi < 0 := by norm_num [scalar, hi]
  constructor
  · apply le_of_lt
    apply (scalar_strictAntiOn.lt_iff_gt hr hl).1
    simpa only [radius_equation] using hls
  · apply le_of_lt
    apply (scalar_strictAntiOn.lt_iff_gt hu hr).1
    simpa only [radius_equation] using hus

/-- The exact formula for the optimal radius. -/
public theorem radius_eq : radius = 1 / (1 + 2 * Real.cos (2 * Real.pi / 9)) :=
  rfl

/-- The optimal radius is strictly positive. -/
public theorem radius_pos : 0 < radius :=
  (by norm_num : (0 : ℝ) < 1 / 3).trans radius_coarse_bounds.1

end DiskCovering.N10

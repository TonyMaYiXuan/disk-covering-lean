module

public import DiskCovering.Exact.Root.SmallRingAlgebra

@[expose] public section

/-! Exact algebraic facts for the regular-wheel radius. -/

noncomputable section

namespace DiskCovering.N9.Root

def radius : ℝ := Exact.Root.SmallRingAlgebra.ringRadius 8
def scalar (r : ℝ) : ℝ := r ^ 2 + 2 * r - 1

theorem radius_ring_relation :
    radius * (1 + 2 * Real.cos (2 * Real.pi / 8)) = 1 :=
  Exact.Root.SmallRingAlgebra.ringRadius_relation (by norm_num : (6 : ℝ) < 8)

theorem radius_coarse_bounds : 1 / 3 < radius ∧ radius < 1 / 2 :=
  Exact.Root.SmallRingAlgebra.ringRadius_bounds (by norm_num)

theorem radius_eq_sqrt_two_sub_one : radius = Real.sqrt 2 - 1 := by
  have hs : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hp : 0 < 1 + Real.sqrt 2 := by positivity
  dsimp [radius, Exact.Root.SmallRingAlgebra.ringRadius]
  rw [show 2 * Real.pi / 8 = Real.pi / 4 by ring, Real.cos_pi_div_four]
  rw [show (1 : ℝ) + 2 * (Real.sqrt 2 / 2) = 1 + Real.sqrt 2 by ring]
  apply (div_eq_iff (ne_of_gt hp)).2
  nlinarith only [hs]

theorem radius_equation : scalar radius = 0 := by
  rw [radius_eq_sqrt_two_sub_one]
  have hs : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  dsimp [scalar]
  nlinarith only [hs]

theorem scalar_strictMonoOn : StrictMonoOn scalar (Set.Icc (1 / 3) (1 / 2)) := by
  intro x hx y hy hxy
  have hf : 0 < x + y + 2 := by linarith [hx.1, hy.1]
  have hm := mul_pos (sub_pos.mpr hxy) hf
  dsimp [scalar]
  nlinarith only [hm]

theorem radius_unique {r : ℝ} (hr : r ∈ Set.Icc (1 / 3) (1 / 2))
    (he : scalar r = 0) : r = radius := by
  apply scalar_strictMonoOn.injOn hr
    ⟨le_of_lt radius_coarse_bounds.1, le_of_lt radius_coarse_bounds.2⟩
  rw [he, radius_equation]

def lower : ℝ := 4142135623730950 / 10 ^ 16
def upper : ℝ := 4142135623730951 / 10 ^ 16

theorem radius_isolated : lower < radius ∧ radius < upper := by
  have hr : radius ∈ Set.Icc (1 / 3) (1 / 2) :=
    ⟨le_of_lt radius_coarse_bounds.1, le_of_lt radius_coarse_bounds.2⟩
  have hl : lower ∈ Set.Icc (1 / 3) (1 / 2) := by norm_num [lower, Set.mem_Icc]
  have hu : upper ∈ Set.Icc (1 / 3) (1 / 2) := by norm_num [upper, Set.mem_Icc]
  have hls : scalar lower < 0 := by norm_num [scalar, lower]
  have hus : 0 < scalar upper := by norm_num [scalar, upper]
  constructor
  · by_contra h
    have hh := scalar_strictMonoOn.monotoneOn hr hl (le_of_not_gt h)
    rw [radius_equation] at hh
    linarith
  · by_contra h
    have hh := scalar_strictMonoOn.monotoneOn hu hr (le_of_not_gt h)
    rw [radius_equation] at hh
    linarith

end DiskCovering.N9.Root

end

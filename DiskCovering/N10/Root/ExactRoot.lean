module

public import DiskCovering.Exact.Root.SmallRingAlgebra

@[expose] public section

/-! Exact algebraic facts for the regular-wheel radius. -/

noncomputable section

namespace DiskCovering.N10.Root

def radius : ℝ := Exact.Root.SmallRingAlgebra.ringRadius 9
def scalar (r : ℝ) : ℝ := 3 * r ^ 3 - 3 * r + 1

theorem radius_ring_relation :
    radius * (1 + 2 * Real.cos (2 * Real.pi / 9)) = 1 :=
  Exact.Root.SmallRingAlgebra.ringRadius_relation (by norm_num : (6 : ℝ) < 9)

theorem radius_coarse_bounds : 1 / 3 < radius ∧ radius < 1 / 2 :=
  Exact.Root.SmallRingAlgebra.ringRadius_bounds (by norm_num)

theorem cosine_equation :
    8 * Real.cos (2 * Real.pi / 9) ^ 3 -
      6 * Real.cos (2 * Real.pi / 9) + 1 = 0 := by
  have hthree := Real.cos_three_mul (2 * Real.pi / 9)
  have he : 3 * (2 * Real.pi / 9) = Real.pi - Real.pi / 3 := by ring
  rw [he, Real.cos_pi_sub, Real.cos_pi_div_three] at hthree
  nlinarith only [hthree]

theorem radius_equation : scalar radius = 0 := by
  have hd := Exact.Root.SmallRingAlgebra.denominator_ne_zero (k := 9) (by norm_num)
  have he := cosine_equation
  dsimp [scalar, radius, Exact.Root.SmallRingAlgebra.ringRadius]
  field_simp [hd]
  nlinarith only [he]

theorem scalar_strictAntiOn : StrictAntiOn scalar (Set.Icc (1 / 3) (1 / 2)) := by
  intro x hx y hy hxy
  have hxx := Exact.Root.SmallRingAlgebra.interval_sq_le hx
  have hyy := Exact.Root.SmallRingAlgebra.interval_sq_le hy
  have hxy' := Exact.Root.SmallRingAlgebra.interval_mul_le hx hy
  have hf : 3 * (x ^ 2 + x * y + y ^ 2) - 3 < 0 := by linarith
  have hm := mul_neg_of_pos_of_neg (sub_pos.mpr hxy) hf
  dsimp [scalar]
  nlinarith only [hm]

theorem radius_unique {r : ℝ} (hr : r ∈ Set.Icc (1 / 3) (1 / 2))
    (he : scalar r = 0) : r = radius := by
  apply scalar_strictAntiOn.injOn hr
    ⟨le_of_lt radius_coarse_bounds.1, le_of_lt radius_coarse_bounds.2⟩
  rw [he, radius_equation]

def lower : ℝ := 3949308436346984 / 10 ^ 16
def upper : ℝ := 3949308436346985 / 10 ^ 16

theorem radius_isolated : lower < radius ∧ radius < upper := by
  have hr : radius ∈ Set.Icc (1 / 3) (1 / 2) :=
    ⟨le_of_lt radius_coarse_bounds.1, le_of_lt radius_coarse_bounds.2⟩
  have hl : lower ∈ Set.Icc (1 / 3) (1 / 2) := by norm_num [lower, Set.mem_Icc]
  have hu : upper ∈ Set.Icc (1 / 3) (1 / 2) := by norm_num [upper, Set.mem_Icc]
  have hls : 0 < scalar lower := by norm_num [scalar, lower]
  have hus : scalar upper < 0 := by norm_num [scalar, upper]
  constructor
  · by_contra h
    have hh := scalar_strictAntiOn.antitoneOn hr hl (le_of_not_gt h)
    rw [radius_equation] at hh
    linarith
  · by_contra h
    have hh := scalar_strictAntiOn.antitoneOn hu hr (le_of_not_gt h)
    rw [radius_equation] at hh
    linarith

end DiskCovering.N10.Root

end

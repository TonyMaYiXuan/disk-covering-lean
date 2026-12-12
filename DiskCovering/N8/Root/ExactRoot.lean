module

public import DiskCovering.Exact.Root.SmallRingAlgebra

@[expose] public section

/-! Exact algebraic facts for the regular-wheel radius. -/

noncomputable section

namespace DiskCovering.N8.Root

def radius : ℝ := Exact.Root.SmallRingAlgebra.ringRadius 7
def scalar (r : ℝ) : ℝ := r ^ 3 - r ^ 2 - 2 * r + 1

theorem radius_ring_relation :
    radius * (1 + 2 * Real.cos (2 * Real.pi / 7)) = 1 :=
  Exact.Root.SmallRingAlgebra.ringRadius_relation (by norm_num : (6 : ℝ) < 7)

theorem radius_coarse_bounds : 1 / 3 < radius ∧ radius < 1 / 2 :=
  Exact.Root.SmallRingAlgebra.ringRadius_bounds (by norm_num)

theorem cosine_equation :
    8 * Real.cos (2 * Real.pi / 7) ^ 3 +
      4 * Real.cos (2 * Real.pi / 7) ^ 2 -
      4 * Real.cos (2 * Real.pi / 7) - 1 = 0 := by
  let θ : ℝ := 2 * Real.pi / 7
  have hperiod : Real.cos (4 * θ) = Real.cos (3 * θ) := by
    calc
      Real.cos (4 * θ) = Real.cos (2 * Real.pi - 3 * θ) := by
        congr 1
        dsimp [θ]
        ring
      _ = Real.cos (3 * θ) := Real.cos_two_pi_sub (3 * θ)
  have hfour : Real.cos (4 * θ) =
      8 * Real.cos θ ^ 4 - 8 * Real.cos θ ^ 2 + 1 := by
    rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul, Real.cos_two_mul]
    ring
  have hthree := Real.cos_three_mul θ
  have hfactor : (Real.cos θ - 1) *
      (8 * Real.cos θ ^ 3 + 4 * Real.cos θ ^ 2 - 4 * Real.cos θ - 1) = 0 := by
    nlinarith only [hperiod, hfour, hthree]
  have hne : Real.cos θ - 1 ≠ 0 := by
    have h := (Exact.Root.SmallRingAlgebra.cosine_bounds (k := 7) (by norm_num)).2
    dsimp [θ]
    linarith
  exact (mul_eq_zero.mp hfactor).resolve_left hne

theorem radius_equation : scalar radius = 0 := by
  have hd := Exact.Root.SmallRingAlgebra.denominator_ne_zero (k := 7) (by norm_num)
  have he := cosine_equation
  dsimp [scalar, radius, Exact.Root.SmallRingAlgebra.ringRadius]
  field_simp [hd]
  nlinarith only [he]

theorem scalar_strictAntiOn : StrictAntiOn scalar (Set.Icc (1 / 3) (1 / 2)) := by
  intro x hx y hy hxy
  have hxx := Exact.Root.SmallRingAlgebra.interval_sq_le hx
  have hyy := Exact.Root.SmallRingAlgebra.interval_sq_le hy
  have hxy' := Exact.Root.SmallRingAlgebra.interval_mul_le hx hy
  have hf : x ^ 2 + x * y + y ^ 2 - x - y - 2 < 0 := by
    linarith [hx.1, hy.1]
  have hm := mul_neg_of_pos_of_neg (sub_pos.mpr hxy) hf
  dsimp [scalar]
  nlinarith only [hm]

theorem radius_unique {r : ℝ} (hr : r ∈ Set.Icc (1 / 3) (1 / 2))
    (he : scalar r = 0) : r = radius := by
  apply scalar_strictAntiOn.injOn hr
    ⟨le_of_lt radius_coarse_bounds.1, le_of_lt radius_coarse_bounds.2⟩
  rw [he, radius_equation]

def lower : ℝ := 4450418679126288 / 10 ^ 16
def upper : ℝ := 4450418679126289 / 10 ^ 16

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

end DiskCovering.N8.Root

end

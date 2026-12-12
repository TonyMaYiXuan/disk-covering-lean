module

public import DiskCovering.N22.Configuration
import Mathlib.Tactic.LinearCombination

namespace DiskCovering.N22
open Root (cosHalf cosHalf_pos denominator halfAngle radius_decimal_bounds radius_sq_mul_denominator)

/-- Positivity of the optimal radius for 22 disks. -/
public theorem radius_pos : 0 < radius := Root.radius_pos

/-- The elementary expression used by the seven-sector construction. -/
public theorem radius_eq : radius = 1 / Real.sqrt
    (32 * Real.cos (Real.pi / 7) ^ 4 - 8 * Real.cos (Real.pi / 7) ^ 2 + 1) := rfl

/-- Eliminate twice the heptagonal cosine using the supplementary angles
`4π/7` and `3π/7`. -/
private theorem denominator_cubic :
    denominator ^ 3 - 19 * denominator ^ 2 + 55 * denominator - 29 = 0 := by
  let t := 2 * cosHalf
  have hangle : 2 * (2 * halfAngle) = Real.pi - 3 * halfAngle := by
    unfold halfAngle
    ring
  have hcos := congrArg Real.cos hangle
  rw [Real.cos_two_mul (2 * halfAngle), Real.cos_two_mul halfAngle,
    Real.cos_pi_sub, Real.cos_three_mul] at hcos
  change 2 * (2 * cosHalf ^ 2 - 1) ^ 2 - 1 = -(4 * cosHalf ^ 3 - 3 * cosHalf) at hcos
  have hfactor : (t + 2) * (t ^ 3 - t ^ 2 - 2 * t + 1) = 0 := by
    dsimp only [t]
    linear_combination 2 * hcos
  have ht : t ^ 3 - t ^ 2 - 2 * t + 1 = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left (by dsimp only [t]; linarith [cosHalf_pos])
  have hd : denominator = 4 * t ^ 2 + 2 * t - 1 := by
    calc
      denominator = 2 * t ^ 4 - 2 * t ^ 2 + 1 := by dsimp only [denominator, t]; ring
      _ = _ := by linear_combination (2 * t + 2) * ht
  rw [hd]
  linear_combination (64 * t ^ 3 + 160 * t ^ 2 - 16 * t - 104) * ht

private noncomputable def cubic (s : ℝ) : ℝ := 29 * s ^ 3 - 55 * s ^ 2 + 19 * s - 1

private theorem reciprocal_root {s d : ℝ} (hs : s * d = 1)
    (hd : d ^ 3 - 19 * d ^ 2 + 55 * d - 29 = 0) : cubic s = 0 := by
  unfold cubic
  linear_combination ((s * d) ^ 2 + s * d + 1 - 19 * s * (s * d + 1) + 55 * s ^ 2) * hs -
    s ^ 3 * hd

private theorem cubic_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 10) :
    cubic x ≤ cubic y := by
  have hxy₀ := mul_nonneg hx (hx.trans hxy)
  have hfactor : 0 ≤ 29 * (x ^ 2 + x * y + y ^ 2) + (19 - 55 * (y + x)) := by
    linarith only [hxy₀, hxy, hy, sq_nonneg x, sq_nonneg y]
  have h := mul_nonneg (sub_nonneg.mpr hxy) hfactor
  unfold cubic
  nlinarith only [h]

/-- Adjacent exact decimal endpoints in the disk-covering atlas. -/
public theorem radius_bounds :
    0.25325145983509235807 ≤ radius ∧
      radius ≤ 0.25325145983509235808 := by
  let lo : ℝ := 0.25325145983509235807
  let hi : ℝ := 0.25325145983509235808
  change lo ≤ radius ∧ radius ≤ hi
  have hzero : cubic (radius ^ 2) = 0 := reciprocal_root radius_sq_mul_denominator denominator_cubic
  have hlo : cubic (lo ^ 2) < 0 := by norm_num [cubic, lo]
  have hhi : 0 < cubic (hi ^ 2) := by norm_num [cubic, hi]
  have hr : radius ^ 2 ≤ 1 / 10 := calc
    radius ^ 2 ≤ (3 / 10 : ℝ) ^ 2 := (sq_le_sq₀ radius_pos.le (by norm_num)).2
      (by linarith [radius_decimal_bounds.2])
    _ ≤ _ := by norm_num
  constructor
  · apply le_of_lt
    apply (sq_lt_sq₀ (by norm_num [lo]) radius_pos.le).mp
    by_contra! h
    have hb := cubic_mono (sq_nonneg radius) h (by norm_num [lo])
    linarith only [hb, hzero, hlo]
  · apply le_of_lt
    apply (sq_lt_sq₀ radius_pos.le (by norm_num [hi])).mp
    by_contra! h
    have hb := cubic_mono (sq_nonneg hi) h hr
    linarith only [hb, hzero, hhi]

end DiskCovering.N22

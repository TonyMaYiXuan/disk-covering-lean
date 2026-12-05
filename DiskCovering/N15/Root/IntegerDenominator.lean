module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Scalar denominator clearing for exact rational row bounds. -/
namespace DiskCovering.N15.Root

theorem contraction_clear_denominators
    (U W qx qy R : ℚ) (hx : 0 < qx) (hy : 0 < qy) (hR : 0 < R) :
    U / (qy * qx) + (W / qy) / R < 1 ↔
      R * U + qx * W < R * qy * qx := by
  have hqx : qx ≠ 0 := ne_of_gt hx
  have hqy : qy ≠ 0 := ne_of_gt hy
  have hRn : R ≠ 0 := ne_of_gt hR
  have hd : 0 < R * qy * qx := by positivity
  have hh : U / (qy * qx) + (W / qy) / R =
      (R * U + qx * W) / (R * qy * qx) := by
    field_simp
  rw [hh, div_lt_one hd]

theorem inclusion_clear_denominators
    (U V W qx qy R : ℚ) (hx : 0 < qx) (hy : 0 < qy) (hR : 0 < R) :
    V / (qy * qx ^ 2) + (U / (qy * qx)) / R + (W / qy) / R ^ 2 < 1 / R ↔
      R ^ 2 * V + R * qx * U + qx ^ 2 * W < R * qy * qx ^ 2 := by
  have hqx : qx ≠ 0 := ne_of_gt hx
  have hqy : qy ≠ 0 := ne_of_gt hy
  have hRn : R ≠ 0 := ne_of_gt hR
  have hd : 0 < R ^ 2 * qy * qx ^ 2 := by positivity
  have hl : V / (qy * qx ^ 2) + (U / (qy * qx)) / R + (W / qy) / R ^ 2 =
      (R ^ 2 * V + R * qx * U + qx ^ 2 * W) / (R ^ 2 * qy * qx ^ 2) := by
    field_simp
  have hr : 1 / R = (R * qy * qx ^ 2) / (R ^ 2 * qy * qx ^ 2) := by
    field_simp
  rw [hl, hr, div_lt_div_iff_of_pos_right hd]

end DiskCovering.N15.Root

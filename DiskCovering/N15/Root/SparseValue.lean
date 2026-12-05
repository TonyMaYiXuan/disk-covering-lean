module

public import DiskCovering.N15.Root.Input
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Exact scaling of sparse quadratic values at a rational center. -/
namespace DiskCovering.N15.Root

def valueNumerator (p : Quadratic) (x : ℕ → ℤ) (q : ℤ) : ℤ :=
  p.constant * q ^ 2 +
    (p.linear.map (fun t => t.1 * x t.2 * q)).sum +
    (p.quadratic.map (fun t => t.1 * x t.2.1 * x t.2.2)).sum

private theorem linear_value_scale (xs : List (ℤ × ℕ))
    (x : ℕ → ℤ) (q : ℤ) (hq : q ≠ 0) :
    (xs.map (fun t => (t.1 : ℚ) * ((x t.2 : ℚ) / (q : ℚ)))).sum * (q : ℚ) ^ 2 =
      ((xs.map (fun t => t.1 * x t.2 * q)).sum : ℚ) := by
  have hqR : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  induction xs with
  | nil => simp
  | cons t xs ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, Int.cast_add, Int.cast_mul]
      rw [ih]
      field_simp

private theorem quadratic_value_scale (xs : List (ℤ × ℕ × ℕ))
    (x : ℕ → ℤ) (q : ℤ) (hq : q ≠ 0) :
    (xs.map (fun t => (t.1 : ℚ) * ((x t.2.1 : ℚ) / (q : ℚ)) *
      ((x t.2.2 : ℚ) / (q : ℚ)))).sum * (q : ℚ) ^ 2 =
      ((xs.map (fun t => t.1 * x t.2.1 * x t.2.2)).sum : ℚ) := by
  have hqR : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  induction xs with
  | nil => simp
  | cons t xs ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, Int.cast_add, Int.cast_mul]
      rw [ih]
      field_simp

/-- Clearing the squared center denominator gives the integer value numerator. -/
theorem valueNumerator_scale (p : Quadratic) (x : ℕ → ℤ) (q : ℤ) (hq : q ≠ 0) :
    p.eval (fun k => (x k : ℚ) / (q : ℚ)) * (q : ℚ) ^ 2 =
      (valueNumerator p x q : ℚ) := by
  unfold Quadratic.eval valueNumerator
  rw [add_mul, add_mul, linear_value_scale _ x q hq, quadratic_value_scale _ x q hq]
  norm_cast

end DiskCovering.N15.Root

module

public import DiskCovering.N15.Root.SparseJacobianFold
public import DiskCovering.N15.Root.CertificateCore
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Exact scaling of integer quadratic derivatives to rational derivatives. -/
namespace DiskCovering.N15.Root

private theorem linear_partial_scale (xs : List (ℤ × ℕ)) (q : ℤ) (j : ℕ) :
    (xs.map (fun t => if t.2 = j then (t.1 : ℚ) else 0)).sum * (q : ℚ) =
      ((xs.map (fun t => if t.2 = j then t.1 * q else 0)).sum : ℚ) := by
  induction xs with
  | nil => simp
  | cons t xs ih =>
      by_cases h : t.2 = j <;>
        simp [h, ih, add_mul, Int.cast_add, Int.cast_mul]

private theorem quadratic_partial_scale (xs : List (ℤ × ℕ × ℕ))
    (x : ℕ → ℤ) (q : ℤ) (hq : q ≠ 0) (j : ℕ) :
    (xs.map (fun t => (t.1 : ℚ) *
      ((if t.2.1 = j then (x t.2.2 : ℚ) / (q : ℚ) else 0) +
       (if t.2.2 = j then (x t.2.1 : ℚ) / (q : ℚ) else 0)))).sum * (q : ℚ) =
      ((xs.map (fun t => t.1 *
        ((if t.2.1 = j then x t.2.2 else 0) +
         (if t.2.2 = j then x t.2.1 else 0)))).sum : ℚ) := by
  have hqR : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  induction xs with
  | nil => simp
  | cons t xs ih =>
      by_cases h1 : t.2.1 = j <;> by_cases h2 : t.2.2 = j <;>
        simp only [List.map_cons, List.sum_cons, add_mul, Int.cast_add, Int.cast_mul,
          h1, h2, ite_true, ite_false, mul_zero, add_zero, zero_add] <;>
        rw [ih] <;> field_simp

/-- Clearing the center denominator gives the exact integer partial numerator. -/
theorem partialNumerator_scale (p : Quadratic) (x : ℕ → ℤ)
    (q : ℤ) (hq : q ≠ 0) (j : ℕ) :
    p.partial (fun k => (x k : ℚ) / (q : ℚ)) j * (q : ℚ) =
      (partialNumerator p x q j : ℚ) := by
  unfold Quadratic.partial partialNumerator
  rw [add_mul, linear_partial_scale, quadratic_partial_scale _ x q hq j]
  norm_cast

end DiskCovering.N15.Root

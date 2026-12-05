module

public import DiskCovering.N20.Root.IntegerArithmetic

@[expose] public section

/-! The integer coefficient mass equals the original rational curvature. -/
namespace DiskCovering.N20.Root.IntegerArithmetic

open Quadratic

private theorem curvature_sum_scale {n : ℕ} (xs : List (QuadraticTerm n))
    (h : ∀ t ∈ xs, t.coefficient.den = 1) :
    Quadratic.sum QuadraticTerm.curvature xs =
      (2 : ℚ) * ((xs.map (fun t => (|t.coefficient.num| : ℤ))).sum : ℚ) := by
  induction xs with
  | nil => simp [Quadratic.sum]
  | cons t ts ih =>
    have ht : t.coefficient.den = 1 := h t (by simp)
    have htail : ∀ u ∈ ts, u.coefficient.den = 1 := by
      intro u hu
      exact h u (by simp [hu])
    have habs : ((|t.coefficient.num| : ℤ) : ℚ) = |t.coefficient| := by
      rw [Int.cast_abs, Rat.intCast_num_of_den_eq_one ht]
    simp only [Quadratic.sum, List.map_cons, List.sum_cons, Int.cast_add, mul_add,
      QuadraticTerm.curvature]
    rw [ih htail, habs]

theorem curvatureNumerator_scale {n : ℕ} (p : Polynomial n) (hp : p.integral = true) :
    (curvatureNumerator p : ℚ) = p.curvature := by
  have hquad := ((integral_parts p).mp hp).2.2
  simpa only [curvatureNumerator, Polynomial.curvature, Int.cast_mul, Int.cast_ofNat] using
    (curvature_sum_scale p.quadratic hquad).symm

end DiskCovering.N20.Root.IntegerArithmetic

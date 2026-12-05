module

public import DiskCovering.N20.Root.IntegerArithmetic

@[expose] public section

/-! Clearing the center denominator preserves actual sparse polynomial values
and derivatives. Integrality is a premise, proved for the input separately. -/
namespace DiskCovering.N20.Root.IntegerArithmetic

open Quadratic

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem linear_value_scale {n : ℕ} (xs : List (LinearTerm n))
    (x : Fin n → ℤ) (q : ℤ) (hq : q ≠ 0)
    (h : ∀ t ∈ xs, t.coefficient.den = 1) :
    Quadratic.sum (fun t => t.evalRat (fun i => (x i : ℚ) / (q : ℚ))) xs *
        (q : ℚ)^2 =
      ((xs.map (fun t => t.coefficient.num * x t.index * q)).sum : ℚ) := by
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  induction xs with
  | nil => simp [Quadratic.sum]
  | cons t ts ih =>
    have ht : t.coefficient.den = 1 := h t (by simp)
    have htail : ∀ u ∈ ts, u.coefficient.den = 1 := by
      intro u hu
      exact h u (by simp [hu])
    have hcoeff : (t.coefficient.num : ℚ) = t.coefficient :=
      Rat.intCast_num_of_den_eq_one ht
    simp only [Quadratic.sum, List.map_cons, List.sum_cons, Int.cast_add, add_mul]
    rw [ih htail]
    congr 1
    simp only [LinearTerm.evalRat, Int.cast_mul]
    conv_lhs => rw [← hcoeff]
    field_simp

private theorem quadratic_value_scale {n : ℕ} (xs : List (QuadraticTerm n))
    (x : Fin n → ℤ) (q : ℤ) (hq : q ≠ 0)
    (h : ∀ t ∈ xs, t.coefficient.den = 1) :
    Quadratic.sum (fun t => t.evalRat (fun i => (x i : ℚ) / (q : ℚ))) xs *
        (q : ℚ)^2 =
      ((xs.map (fun t => t.coefficient.num * x t.left * x t.right)).sum : ℚ) := by
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  induction xs with
  | nil => simp [Quadratic.sum]
  | cons t ts ih =>
    have ht : t.coefficient.den = 1 := h t (by simp)
    have htail : ∀ u ∈ ts, u.coefficient.den = 1 := by
      intro u hu
      exact h u (by simp [hu])
    have hcoeff : (t.coefficient.num : ℚ) = t.coefficient :=
      Rat.intCast_num_of_den_eq_one ht
    simp only [Quadratic.sum, List.map_cons, List.sum_cons, Int.cast_add, add_mul]
    rw [ih htail]
    congr 1
    simp only [QuadraticTerm.evalRat, Int.cast_mul]
    conv_lhs => rw [← hcoeff]
    field_simp

theorem valueNumerator_scale {n : ℕ} (p : Polynomial n) (x : Fin n → ℤ)
    (q : ℤ) (hq : q ≠ 0) (hp : p.integral = true) :
    p.evalRat (fun i => (x i : ℚ) / (q : ℚ)) * (q : ℚ)^2 =
      (valueNumerator p x q : ℚ) := by
  obtain ⟨hc, hl, hquad⟩ := (integral_parts p).mp hp
  have hcoeff : (p.constant.num : ℚ) = p.constant :=
    Rat.intCast_num_of_den_eq_one hc
  unfold Polynomial.evalRat valueNumerator
  rw [add_mul, add_mul, linear_value_scale _ x q hq hl,
    quadratic_value_scale _ x q hq hquad]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, hcoeff]

private theorem linear_partial_scale {n : ℕ} (xs : List (LinearTerm n))
    (q : ℤ) (j : Fin n) (h : ∀ t ∈ xs, t.coefficient.den = 1) :
    Quadratic.sum (fun t => t.partialRat j) xs * (q : ℚ) =
      ((xs.map (fun t => if j = t.index then t.coefficient.num * q else 0)).sum : ℚ) := by
  induction xs with
  | nil => simp [Quadratic.sum]
  | cons t ts ih =>
    have ht : t.coefficient.den = 1 := h t (by simp)
    have htail : ∀ u ∈ ts, u.coefficient.den = 1 := by
      intro u hu
      exact h u (by simp [hu])
    have hcoeff : (t.coefficient.num : ℚ) = t.coefficient :=
      Rat.intCast_num_of_den_eq_one ht
    simp only [Quadratic.sum, List.map_cons, List.sum_cons, Int.cast_add, add_mul]
    rw [ih htail]
    congr 1
    by_cases hj : j = t.index <;>
      simp [LinearTerm.partialRat, hj, hcoeff]

private theorem quadratic_partial_scale {n : ℕ} (xs : List (QuadraticTerm n))
    (x : Fin n → ℤ) (q : ℤ) (hq : q ≠ 0) (j : Fin n)
    (h : ∀ t ∈ xs, t.coefficient.den = 1) :
    Quadratic.sum (fun t => t.partialRat (fun i => (x i : ℚ) / (q : ℚ)) j) xs *
        (q : ℚ) =
      ((xs.map (fun t => t.coefficient.num *
        ((if j = t.left then x t.right else 0) +
         (if j = t.right then x t.left else 0)))).sum : ℚ) := by
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  induction xs with
  | nil => simp [Quadratic.sum]
  | cons t ts ih =>
    have ht : t.coefficient.den = 1 := h t (by simp)
    have htail : ∀ u ∈ ts, u.coefficient.den = 1 := by
      intro u hu
      exact h u (by simp [hu])
    have hcoeff : (t.coefficient.num : ℚ) = t.coefficient :=
      Rat.intCast_num_of_den_eq_one ht
    simp only [Quadratic.sum, List.map_cons, List.sum_cons, Int.cast_add, add_mul]
    rw [ih htail]
    congr 1
    simp only [QuadraticTerm.partialRat, Int.cast_mul, Int.cast_add]
    conv_lhs => rw [← hcoeff]
    split_ifs <;>
      (try simp only [Int.cast_zero, mul_zero, zero_mul, add_zero, zero_add]) <;>
      field_simp

theorem partialNumerator_scale {n : ℕ} (p : Polynomial n) (x : Fin n → ℤ)
    (q : ℤ) (hq : q ≠ 0) (j : Fin n) (hp : p.integral = true) :
    p.partialRat (fun i => (x i : ℚ) / (q : ℚ)) j * (q : ℚ) =
      (partialNumerator p x q j : ℚ) := by
  obtain ⟨_, hl, hquad⟩ := (integral_parts p).mp hp
  unfold Polynomial.partialRat partialNumerator
  rw [add_mul, linear_partial_scale _ q j hl,
    quadratic_partial_scale _ x q hq j hquad]
  norm_cast

end DiskCovering.N20.Root.IntegerArithmetic

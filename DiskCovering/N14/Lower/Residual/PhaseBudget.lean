module

public import Mathlib.Tactic

@[expose] public section

/-! Linear identities for the original subset responsibility budgets.
For B11 their multipliers come directly from
  sum_S gap ≤ min (1, |S| A, h_C + |S\C| A).
There is no vertex or active-constraint enumeration. Zero slacks are allowed.
The checker is also usable for the ten B10 simplex coordinates. -/

namespace DiskCovering.N14.Lower.Residual.PhaseBudget
open scoped BigOperators

structure Certificate (n m s : ℕ) where
  lower : Fin m → ℚ
  upper : Fin m → ℚ
  lowerMultiplier : Fin m → Fin s → ℚ
  upperMultiplier : Fin m → Fin s → ℚ

def check {n m s : ℕ} (c : Certificate n m s)
    (constant : Fin n → ℚ) (slack : Fin s → Fin n → ℚ)
    (phase : Fin m → Fin n → ℚ) : Bool := decide (
  (∀ k l, 0 ≤ c.lowerMultiplier k l ∧ 0 ≤ c.upperMultiplier k l) ∧
  (∀ k i, phase k i-c.lower k*constant i =
    ∑ l, c.lowerMultiplier k l*slack l i) ∧
  (∀ k i, c.upper k*constant i-phase k i =
    ∑ l, c.upperMultiplier k l*slack l i))

noncomputable def linear {n : ℕ} (a : Fin n → ℚ) (y : Fin n → ℝ) : ℝ :=
  ∑ i, (a i : ℝ)*y i

theorem linear_sum {n s : ℕ} (a : Fin s → ℚ)
    (rows : Fin s → Fin n → ℚ) (y : Fin n → ℝ) :
    linear (fun i => ∑ l, a l*rows l i) y =
      ∑ l, (a l : ℝ)*linear (rows l) y := by
  simp only [linear, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem sound {n m s : ℕ} (c : Certificate n m s)
    (constant : Fin n → ℚ) (slack : Fin s → Fin n → ℚ)
    (phase : Fin m → Fin n → ℚ)
    (hc : check c constant slack phase = true)
    (y : Fin n → ℝ) (hnormal : linear constant y = 1)
    (hslack : ∀ l, 0 ≤ linear (slack l) y) (k : Fin m) :
    (c.lower k : ℝ) ≤ linear (phase k) y ∧
      linear (phase k) y ≤ (c.upper k : ℝ) := by
  rcases of_decide_eq_true hc with ⟨hpositive,hl,hu⟩
  have hlow : 0 ≤ linear (fun i => phase k i-c.lower k*constant i) y := by
    have hid : (fun i => phase k i-c.lower k*constant i) =
        (fun i => ∑ l, c.lowerMultiplier k l*slack l i) := funext (hl k)
    rw [hid, linear_sum]
    exact Finset.sum_nonneg (fun l _ => mul_nonneg
      (by exact_mod_cast (hpositive k l).1) (hslack l))
  have hupp : 0 ≤ linear (fun i => c.upper k*constant i-phase k i) y := by
    have hid : (fun i => c.upper k*constant i-phase k i) =
        (fun i => ∑ l, c.upperMultiplier k l*slack l i) := funext (hu k)
    rw [hid, linear_sum]
    exact Finset.sum_nonneg (fun l _ => mul_nonneg
      (by exact_mod_cast (hpositive k l).2) (hslack l))
  have hlid : linear (fun i => phase k i-c.lower k*constant i) y =
      linear (phase k) y-(c.lower k : ℝ)*linear constant y := by
    simp only [linear, Rat.cast_sub, Rat.cast_mul, sub_mul,
      Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have huid : linear (fun i => c.upper k*constant i-phase k i) y =
      (c.upper k : ℝ)*linear constant y-linear (phase k) y := by
    simp only [linear, Rat.cast_sub, Rat.cast_mul, sub_mul,
      Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hlid,hnormal] at hlow
  rw [huid,hnormal] at hupp
  constructor <;> linarith

end DiskCovering.N14.Lower.Residual.PhaseBudget

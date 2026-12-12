module

public import DiskCovering.Exact.Interval.IntervalHorner
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section

namespace DiskCovering.Exact.Root.IntervalHorner
open Interval.IntervalHorner (eval)

noncomputable def polynomial : List ℤ → Polynomial ℝ
  | [] => 0
  | a :: cs => Polynomial.C (a : ℝ) + Polynomial.X * polynomial cs

theorem polynomial_eval (cs : List ℤ) (x : ℝ) :
    (polynomial cs).eval x = eval cs x := by
  induction cs with
  | nil => simp [polynomial, eval]
  | cons a cs ih => simp [polynomial, eval, ih]

theorem polynomial_coeff (cs : List ℤ) (n : ℕ) :
    (polynomial cs).coeff n = ((cs[n]?.getD 0 : ℤ) : ℝ) := by
  induction cs generalizing n with
  | nil => simp [polynomial]
  | cons a cs ih =>
    cases n with
    | zero => simp [polynomial]
    | succ n =>
      rw [polynomial, Polynomial.coeff_add, Polynomial.coeff_C,
        ite_eq_right (Nat.succ_ne_zero n), zero_add, Polynomial.coeff_X_mul]
      exact ih n

theorem polynomial_natDegree_le (cs : List ℤ) :
    (polynomial cs).natDegree ≤ cs.length - 1 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [polynomial_coeff]
  have hi : cs.length ≤ n := by omega
  simp [List.getElem?_eq_none hi]

theorem eval_append_single (cs : List ℤ) (a : ℤ) (x : ℝ) :
    eval (cs ++ [a]) x = eval cs x + (a : ℝ)*x^cs.length := by
  induction cs with
  | nil => simp [eval]
  | cons b cs ih =>
    simp only [List.cons_append, eval, List.length_cons, ih, pow_succ]
    ring

theorem eval_neg_map (cs : List ℤ) (x : ℝ) :
    eval (cs.map (- ·)) x = - eval cs x := by
  induction cs with
  | nil => simp [eval]
  | cons a cs ih => simp [eval, ih]; ring

/-- Reciprocity uses the literal coefficient-list length, even with zero padding. -/
theorem eval_reverse_mul_pow (cs : List ℤ) (x : ℝ) (hx : x ≠ 0) :
    eval cs.reverse (1/x) * x^cs.length = x * eval cs x := by
  induction cs with
  | nil => simp [eval]
  | cons a cs ih =>
    have hp : (1/x)^cs.length * x^cs.length = 1 := by
      rw [← mul_pow, one_div_mul_cancel hx, one_pow]
    rw [List.reverse_cons, eval_append_single, List.length_reverse, List.length_cons, pow_succ]
    calc
      _ = (eval cs.reverse (1/x)*x^cs.length)*x +
          (a : ℝ)*((1/x)^cs.length*x^cs.length)*x := by ring
      _ = (x*eval cs x)*x + (a : ℝ)*1*x := by rw [ih, hp]
      _ = x*eval (a::cs) x := by simp only [eval]; ring

theorem reciprocal_root (cs : List ℤ) {x : ℝ} (hx : x ≠ 0) (hz : eval cs x = 0) :
    eval (cs.reverse.map (- ·)) (1/x) = 0 := by
  have h := eval_reverse_mul_pow cs x hx
  rw [hz, mul_zero] at h
  have hr : eval cs.reverse (1/x) = 0 :=
    (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hx)
  rw [eval_neg_map, hr, neg_zero]


end DiskCovering.Exact.Root.IntervalHorner

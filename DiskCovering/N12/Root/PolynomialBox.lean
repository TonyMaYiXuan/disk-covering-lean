module

public import DiskCovering.Exact.Interval.IntervalArithmetic
public import DiskCovering.Exact.Root.RootIsolation
public import Mathlib.Tactic

@[expose] public section

/-! Polynomial divided differences on a rational box.

For every expression, `slope` gives the exact identity
`f x - f y = ∑ i, slope i * (x i-y i)`.  Rational interval evaluation encloses
each slope for two arbitrary points of the box.  This proves the contraction
estimate algebraically, without assuming a derivative or testing sample points.
The same syntax has a separate computable rational interpretation. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N12.Root.PolynomialBox

open scoped BigOperators

inductive Expr (n : ℕ) where
  | constant : ℚ → Expr n
  | variable : Fin n → Expr n
  | add : Expr n → Expr n → Expr n
  | mul : Expr n → Expr n → Expr n
  | neg : Expr n → Expr n
  deriving Repr, DecidableEq

namespace Expr

def pow {n : ℕ} (e : Expr n) : ℕ → Expr n
  | 0 => .constant 1
  | k+1 => .mul e (pow e k)

instance {n : ℕ} : Add (Expr n) := ⟨Expr.add⟩
instance {n : ℕ} : Mul (Expr n) := ⟨Expr.mul⟩
instance {n : ℕ} : Neg (Expr n) := ⟨Expr.neg⟩
instance {n : ℕ} : Sub (Expr n) := ⟨fun a b => .add a (.neg b)⟩
instance {n k : ℕ} : OfNat (Expr n) k := ⟨.constant k⟩
instance {n : ℕ} : Pow (Expr n) ℕ := ⟨Expr.pow⟩

noncomputable def eval {n : ℕ} : Expr n → (Fin n → ℝ) → ℝ
  | .constant a, _ => a
  | .variable i, x => x i
  | .add a b, x => eval a x + eval b x
  | .mul a b, x => eval a x * eval b x
  | .neg a, x => -eval a x

def evalRat {n : ℕ} : Expr n → (Fin n → ℚ) → ℚ
  | .constant a, _ => a
  | .variable i, x => x i
  | .add a b, x => evalRat a x + evalRat b x
  | .mul a b, x => evalRat a x * evalRat b x
  | .neg a, x => -evalRat a x

noncomputable def slope {n : ℕ} : Expr n → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ
  | .constant _, _, _, _ => 0
  | .variable j, _, _, i => if i = j then 1 else 0
  | .add a b, x, y, i => slope a x y i + slope b x y i
  | .mul a b, x, y, i => eval a x*slope b x y i + eval b y*slope a x y i
  | .neg a, x, y, i => -slope a x y i

def slopeRat {n : ℕ} : Expr n → (Fin n → ℚ) → (Fin n → ℚ) → Fin n → ℚ
  | .constant _, _, _, _ => 0
  | .variable j, _, _, i => if i = j then 1 else 0
  | .add a b, x, y, i => slopeRat a x y i + slopeRat b x y i
  | .mul a b, x, y, i => evalRat a x*slopeRat b x y i + evalRat b y*slopeRat a x y i
  | .neg a, x, y, i => -slopeRat a x y i

def range {n : ℕ} : Expr n → (Fin n → Exact.Interval.Bounds) → Exact.Interval.Bounds
  | .constant a, _ => Exact.Interval.pointBounds a
  | .variable i, b => b i
  | .add a c, b => Exact.Interval.addBounds (range a b) (range c b)
  | .mul a c, b => Exact.Interval.mulBounds (range a b) (range c b)
  | .neg a, b => Exact.Interval.negBounds (range a b)

def slopeRange {n : ℕ} : Expr n → (Fin n → Exact.Interval.Bounds) → Fin n → Exact.Interval.Bounds
  | .constant _, _, _ => Exact.Interval.pointBounds 0
  | .variable j, _, i => Exact.Interval.pointBounds (if i = j then 1 else 0)
  | .add a c, b, i => Exact.Interval.addBounds (slopeRange a b i) (slopeRange c b i)
  | .mul a c, b, i => Exact.Interval.addBounds
      (Exact.Interval.mulBounds (range a b) (slopeRange c b i))
      (Exact.Interval.mulBounds (range c b) (slopeRange a b i))
  | .neg a, b, i => Exact.Interval.negBounds (slopeRange a b i)

theorem eval_pow {n : ℕ} (e : Expr n) (k : ℕ) (x : Fin n → ℝ) :
    eval (e^k) x = eval e x ^ k := by
  change eval (Expr.pow e k) x = eval e x ^ k
  induction k with
  | zero => simp [Expr.pow,eval]
  | succ k ih =>
      simp only [Expr.pow,eval,ih,pow_succ']

theorem evalRat_cast {n : ℕ} (e : Expr n) (x : Fin n → ℚ) :
    (evalRat e x : ℝ) = eval e (fun i => (x i : ℝ)) := by
  induction e with
  | constant a => rfl
  | «variable» i => rfl
  | add a b ha hb => simp only [evalRat, eval, Rat.cast_add, ha, hb]
  | mul a b ha hb => simp only [evalRat, eval, Rat.cast_mul, ha, hb]
  | neg a ha => simp only [evalRat, eval, Rat.cast_neg, ha]

theorem slopeRat_cast {n : ℕ} (e : Expr n) (x y : Fin n → ℚ) (i : Fin n) :
    (slopeRat e x y i : ℝ) =
      slope e (fun j => (x j : ℝ)) (fun j => (y j : ℝ)) i := by
  induction e with
  | constant a => simp [slopeRat, slope]
  | «variable» j => by_cases h : i = j <;> simp [slopeRat, slope, h]
  | add a b ha hb => simp only [slopeRat, slope, Rat.cast_add, ha, hb]
  | mul a b ha hb =>
      simp only [slopeRat, slope, Rat.cast_add, Rat.cast_mul, evalRat_cast, ha, hb]
  | neg a ha => simp only [slopeRat, slope, Rat.cast_neg, ha]

theorem range_sound {n : ℕ} (e : Expr n) (b : Fin n → Exact.Interval.Bounds)
    {x : Fin n → ℝ} (hx : ∀ i, Exact.Interval.Contains (b i) (x i)) :
    Exact.Interval.Contains (range e b) (eval e x) := by
  induction e with
  | constant a => exact Exact.Interval.pointBounds_contains a
  | «variable» i => exact hx i
  | add a c ha hc => exact Exact.Interval.addBounds_contains ha hc
  | mul a c ha hc => exact Exact.Interval.mulBounds_contains ha hc
  | neg a ha => exact Exact.Interval.negBounds_contains ha

theorem slopeRange_sound {n : ℕ} (e : Expr n) (b : Fin n → Exact.Interval.Bounds)
    {x y : Fin n → ℝ} (hx : ∀ i, Exact.Interval.Contains (b i) (x i))
    (hy : ∀ i, Exact.Interval.Contains (b i) (y i)) (i : Fin n) :
    Exact.Interval.Contains (slopeRange e b i) (slope e x y i) := by
  induction e with
  | constant a =>
      simpa only [slopeRange, slope, Rat.cast_zero] using Exact.Interval.pointBounds_contains 0
  | «variable» j =>
      by_cases h : i = j <;>
        simpa only [slopeRange, slope, h, ite_true, ite_false, Rat.cast_zero, Rat.cast_one]
          using Exact.Interval.pointBounds_contains (if i = j then 1 else 0)
  | add a c ha hc => exact Exact.Interval.addBounds_contains ha hc
  | mul a c ha hc =>
      exact Exact.Interval.addBounds_contains
        (Exact.Interval.mulBounds_contains (range_sound a b hx) hc)
        (Exact.Interval.mulBounds_contains (range_sound c b hy) ha)
  | neg a ha => exact Exact.Interval.negBounds_contains ha

theorem difference {n : ℕ} (e : Expr n) (x y : Fin n → ℝ) :
    eval e x - eval e y = ∑ i, slope e x y i*(x i-y i) := by
  induction e with
  | constant a => simp [eval, slope]
  | «variable» j => simp [eval, slope, ite_mul]
  | add a b ha hb =>
      simp only [eval, slope, add_mul, Finset.sum_add_distrib]
      rw [← ha, ← hb]
      ring
  | mul a b ha hb =>
      simp only [eval, slope, add_mul, mul_assoc, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      rw [← ha, ← hb]
      ring
  | neg a ha =>
      simp only [eval, slope, neg_mul, Finset.sum_neg_distrib]
      rw [← ha]
      ring

theorem difference_bound {n : ℕ} (e : Expr n) (b : Fin n → Exact.Interval.Bounds)
    {x y : Fin n → ℝ} (hx : ∀ i, Exact.Interval.Contains (b i) (x i))
    (hy : ∀ i, Exact.Interval.Contains (b i) (y i)) {ε : ℚ} (heps : 0 ≤ ε)
    (hbound : ∀ i, Exact.Interval.absUpper (slopeRange e b i) ≤ ε) :
    |eval e x - eval e y| ≤ (n : ℝ)*(ε : ℝ)*‖x-y‖ := by
  have hε : (0 : ℝ) ≤ ε := by exact_mod_cast heps
  have hs (i : Fin n) : |slope e x y i| ≤ (ε : ℝ) :=
    (Exact.Interval.absUpper_sound (slopeRange_sound e b hx hy i)).trans
      (by exact_mod_cast hbound i)
  have hd (i : Fin n) : |x i-y i| ≤ ‖x-y‖ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x-y) i
  rw [difference]
  calc
    |∑ i, slope e x y i*(x i-y i)| ≤ ∑ i, |slope e x y i*(x i-y i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |slope e x y i| * |x i-y i| := by simp only [abs_mul]
    _ ≤ ∑ _ : Fin n, (ε : ℝ)*‖x-y‖ :=
      Finset.sum_le_sum (fun i _ => mul_le_mul (hs i) (hd i) (abs_nonneg _) hε)
    _ = (n : ℝ)*(ε : ℝ)*‖x-y‖ := by simp [mul_assoc]

def sum {n : ℕ} : List (Expr n) → Expr n
  | [] => .constant 0
  | a :: cs => .add a (sum cs)

theorem eval_sum {n : ℕ} (cs : List (Expr n)) (x : Fin n → ℝ) :
    eval (sum cs) x = (cs.map (fun e => eval e x)).sum := by
  induction cs with
  | nil => simp [sum, eval]
  | cons a cs ih => simp only [sum, eval, List.map_cons, List.sum_cons, ih]

def sumFin {n m : ℕ} (f : Fin m → Expr n) : Expr n := sum (List.ofFn f)

theorem eval_sumFin {n m : ℕ} (f : Fin m → Expr n) (x : Fin n → ℝ) :
    eval (sumFin f) x = ∑ i, eval (f i) x := by
  rw [sumFin, eval_sum, List.map_ofFn, List.sum_ofFn]
  rfl

end Expr

def Box {n : ℕ} (b : Fin n → Exact.Interval.Bounds) : Set (Fin n → ℝ) :=
  {x | ∀ i, Exact.Interval.Contains (b i) (x i)}

theorem box_complete {n : ℕ} (b : Fin n → Exact.Interval.Bounds) : IsComplete (Box b) := by
  have hc : IsClosed (Box b) := by
    have he : Box b = ⋂ i, {x : Fin n → ℝ |
        ((b i).lo : ℝ) ≤ x i ∧ x i ≤ ((b i).hi : ℝ)} := by
      ext x; simp only [Box, Set.mem_ofPred_eq, Set.mem_iInter, Exact.Interval.Contains]
    rw [he]
    apply isClosed_iInter
    intro i
    exact (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const)
  exact hc.isComplete

theorem norm_le_of_box {n : ℕ} (center : Fin n → ℚ) (ε : ℚ)
    {x : Fin n → ℝ}
    (hx : ∀ i, Exact.Interval.Contains ⟨center i-ε,center i+ε⟩ (x i)) (he : 0 ≤ ε) :
    ‖x-(fun i => (center i : ℝ))‖ ≤ (ε : ℝ) := by
  have heR : (0 : ℝ) ≤ ε := by exact_mod_cast he
  apply (pi_norm_le_iff_of_nonneg heR).mpr
  intro i
  have hi := hx i
  simp only [Exact.Interval.Contains, Rat.cast_sub, Rat.cast_add] at hi
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩

theorem box_of_norm_le {n : ℕ} (center : Fin n → ℚ) (ε : ℚ)
    {x : Fin n → ℝ} (hx : ‖x-(fun i => (center i : ℝ))‖ ≤ (ε : ℝ)) :
    ∀ i, Exact.Interval.Contains ⟨center i-ε,center i+ε⟩ (x i) := by
  intro i
  have hnorm : |x i-(center i : ℝ)| ≤ ‖x-(fun j => (center j : ℝ))‖ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      norm_le_pi_norm (x-(fun j => (center j : ℝ))) i
  have hi : |x i-(center i : ℝ)| ≤ (ε : ℝ) := by
    exact hnorm.trans hx
  obtain ⟨hl,hu⟩ := abs_le.mp hi
  simp only [Exact.Interval.Contains, Rat.cast_sub, Rat.cast_add]
  constructor <;> linarith

end DiskCovering.N12.Root.PolynomialBox

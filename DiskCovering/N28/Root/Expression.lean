module

public import DiskCovering.N28.Root.Data
public import DiskCovering.Exact.Interval.ArithmeticDeriv
public import DiskCovering.Exact.Interval.IntervalRounded
public import DiskCovering.Exact.Interval.IntervalArithmetic

@[expose] public section

/-! Real contact expressions with sparse symbolic partials. All interval computations
validate reciprocal and square-root domains. The evaluator can refuse a bound. -/
namespace DiskCovering.N28.Root
open Exact.Interval (deriv_inv_form deriv_sqrt_form)

inductive Expr where
  | coord (i : Fin 52)
  | lit (a : ℚ)
  | add (a b : Expr)
  | neg (a : Expr)
  | mul (a b : Expr)
  | inv (a : Expr)
  | sqrt (a : Expr)
  deriving Inhabited

namespace Expr
noncomputable def eval (x : Vector) : Expr → ℝ
  | .coord k => x k
  | .lit c => c
  | .add a b => eval x a + eval x b
  | .neg a => -eval x a
  | .mul a b => eval x a * eval x b
  | .inv a => (eval x a)⁻¹
  | .sqrt a => Real.sqrt (eval x a)

def isZero : Expr → Bool
  | .lit q => decide (q = 0)
  | _ => false

theorem eval_zero (x : Vector) {e : Expr} (h : isZero e = true) : eval x e = 0 := by
  cases e <;> simp_all [isZero, eval]

def plus (a b : Expr) : Expr :=
  if a.isZero then b else if b.isZero then a else .add a b

def prod (a b : Expr) : Expr :=
  if a.isZero || b.isZero then .lit 0 else .mul a b

def negative (a : Expr) : Expr := if a.isZero then .lit 0 else .neg a

@[simp] theorem eval_plus (x : Vector) (a b : Expr) :
    eval x (plus a b) = eval x a + eval x b := by
  unfold plus
  split_ifs with ha hb
  · rw [eval_zero x ha, zero_add]
  · rw [eval_zero x hb, add_zero]
  · rfl

@[simp] theorem eval_prod (x : Vector) (a b : Expr) :
    eval x (prod a b) = eval x a * eval x b := by
  unfold prod
  split_ifs with h
  · rcases Bool.or_eq_true_iff.mp h with ha | hb
    · simp [eval, eval_zero x ha]
    · simp [eval, eval_zero x hb]
  · rfl

@[simp] theorem eval_negative (x : Vector) (a : Expr) :
    eval x (negative a) = -eval x a := by
  unfold negative
  split_ifs with ha
  · simp [eval, eval_zero x ha]
  · rfl

def partialE (k : Fin 52) : Expr → Expr
  | .coord i => .lit (if i = k then 1 else 0)
  | .lit _ => .lit 0
  | .add a b => plus (partialE k a) (partialE k b)
  | .neg a => negative (partialE k a)
  | .mul a b => plus (prod (partialE k a) b) (prod a (partialE k b))
  | .inv a => negative (prod (prod (partialE k a) (.inv a)) (.inv a))
  | .sqrt a => prod (partialE k a) (.inv (.mul (.lit 2) (.sqrt a)))

def Regular (x : Vector) : Expr → Prop
  | .coord _ | .lit _ => True
  | .add a b | .mul a b => Regular x a ∧ Regular x b
  | .neg a => Regular x a
  | .inv a => Regular x a ∧ eval x a ≠ 0
  | .sqrt a => Regular x a ∧ 0 < eval x a

/-- The symbolic partial is the ordinary analytic derivative in the actual coordinate. -/
theorem partial_correct (x : Vector) (k : Fin 52) (e : Expr) (h : Regular x e) :
    HasDerivAt (fun t => eval (Function.update x k t) e)
      (eval x (partialE k e)) (x k) := by
  induction e with
  | coord i =>
    by_cases hi : i = k
    · subst i
      simpa [eval, partialE] using! hasDerivAt_id' (x k)
    · simpa [eval,partialE,Function.update_of_ne hi,hi] using hasDerivAt_const (x k) (x i)
  | lit a => simpa [eval,partialE] using hasDerivAt_const (x k) (a : ℝ)
  | add a b ih jh => simpa [partialE,eval] using! (ih h.1).add (jh h.2)
  | mul a b ih jh =>
    simpa [partialE,eval] using! (ih h.1).mul (jh h.2)
  | neg a ih => simpa [partialE,eval] using! (ih h).neg
  | inv a ih =>
    have hn : eval (Function.update x k (x k)) a ≠ 0 := by simpa using h.2
    simpa [partialE,eval] using deriv_inv_form (ih h.1) hn
  | sqrt a ih =>
    have hn : eval (Function.update x k (x k)) a ≠ 0 := by simpa using h.2.ne'
    simpa [partialE,eval] using deriv_sqrt_form (ih h.1) hn

open Exact.Interval
def scale : ℕ := 10^85
def rounded (a : Bounds) : Bounds := Exact.Interval.Rounded.outward scale a

def sqrtFloor (q : ℚ) : ℕ :=
  Nat.sqrt ((q.num.toNat * scale^2) / q.den)

def sqrtProposal (a : Bounds) : Bounds :=
  ⟨(sqrtFloor a.lo : ℚ) / scale, ((sqrtFloor a.hi + 1 : ℕ) : ℚ) / scale⟩

/-- Every branch returns a regular real expression on the input box,
including strict positivity before differentiating a radical. -/
def bounds (b : Fin 52 → Bounds) : Expr → Option Bounds
  | .coord i => some (b i)
  | .lit q => some (pointBounds q)
  | .add a c => do return addBounds (← bounds b a) (← bounds b c)
  | .neg a => do return negBounds (← bounds b a)
  | .mul a c => do return rounded (mulBounds (← bounds b a) (← bounds b c))
  | .inv a => do
      let v ← bounds b a
      let w := rounded ⟨v.hi⁻¹, v.lo⁻¹⟩
      if CheckInv v w then return w else none
  | .sqrt a => do
      let v ← bounds b a
      let w := sqrtProposal v
      if 0 < v.lo ∧ CheckSqrt v w then return w else none

theorem bounds_sound {x : Vector} {b : Fin 52 → Bounds}
    (hx : ∀ i, Contains (b i) (x i)) (e : Expr) {w : Bounds}
    (hw : bounds b e = some w) : Regular x e ∧ Contains w (eval x e) := by
  induction e generalizing w with
  | coord i =>
    simp only [bounds, Option.some.injEq] at hw
    subst w
    exact ⟨trivial,hx i⟩
  | lit a =>
    simp only [bounds, Option.some.injEq] at hw
    subst w
    exact ⟨trivial,pointBounds_contains a⟩
  | add a c ih jh =>
    cases ha : bounds b a with
    | none => simp [bounds,ha] at hw
    | some u =>
      cases hc : bounds b c with
      | none => simp [bounds,ha,hc] at hw
      | some v =>
        simp [bounds,ha,hc] at hw
        subst w
        exact ⟨⟨(ih ha).1,(jh hc).1⟩, addBounds_contains (ih ha).2 (jh hc).2⟩
  | mul a c ih jh =>
    cases ha : bounds b a with
    | none => simp [bounds,ha] at hw
    | some u =>
      cases hc : bounds b c with
      | none => simp [bounds,ha,hc] at hw
      | some v =>
        simp [bounds,ha,hc] at hw
        subst w
        exact ⟨⟨(ih ha).1,(jh hc).1⟩, Exact.Interval.Rounded.outward_contains _ _
          (mulBounds_contains (ih ha).2 (jh hc).2)⟩
  | neg a ih =>
    cases ha : bounds b a with
    | none => simp [bounds,ha] at hw
    | some u =>
      simp [bounds,ha] at hw
      subst w
      exact ⟨(ih ha).1, negBounds_contains (ih ha).2⟩
  | inv a ih =>
    cases ha : bounds b a with
    | none => simp [bounds,ha] at hw
    | some u =>
      by_cases hc : CheckInv u (rounded ⟨u.hi⁻¹,u.lo⁻¹⟩)
      · simp [bounds,ha,hc] at hw
        subst w
        exact ⟨⟨(ih ha).1, Exact.Interval.ne_zero hc.1 (ih ha).2⟩, Exact.Interval.inv hc (ih ha).2⟩
      · simp [bounds,ha,hc] at hw
  | sqrt a ih =>
    cases ha : bounds b a with
    | none => simp [bounds,ha] at hw
    | some u =>
      by_cases hc : 0 < u.lo ∧ CheckSqrt u (sqrtProposal u)
      · simp [bounds,ha,hc] at hw
        subst w
        have hp : (0 : ℝ) < (u.lo : ℝ) := by exact_mod_cast hc.1
        exact ⟨⟨(ih ha).1, hp.trans_le (ih ha).2.1⟩, Exact.Interval.sqrt hc.2 (ih ha).2⟩
      · simp [bounds,ha,hc] at hw

end Expr
end DiskCovering.N28.Root

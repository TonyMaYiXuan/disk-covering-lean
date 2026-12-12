module

public import DiskCovering.Exact.Interval.Interval

@[expose] public section

/-! Executable rational checks with a real interpretation.

The same `Formula.check` is run outside the kernel and occurs in `check_sound`.
There is no second verifier implementation or success axiom. Inputs are fixed
by the importing model and must already have proved rational enclosures.
-/
namespace DiskCovering.Exact.Certificate.FiniteChecks
open DiskCovering.Exact.Interval

def addHull (a b : Bounds) : Bounds := ⟨a.lo + b.lo, a.hi + b.hi⟩
def negHull (a : Bounds) : Bounds := ⟨-a.hi, -a.lo⟩
def mulHull (a b : Bounds) : Bounds :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩

theorem addHull_sound {a b : Bounds} {x y : ℝ}
    (hx : Contains a x) (hy : Contains b y) : Contains (addHull a b) (x+y) :=
  DiskCovering.Exact.Interval.add ⟨le_rfl, le_rfl⟩ hx hy

theorem negHull_sound {a : Bounds} {x : ℝ}
    (hx : Contains a x) : Contains (negHull a) (-x) :=
  DiskCovering.Exact.Interval.neg ⟨le_rfl, le_rfl⟩ hx

theorem mulHull_sound {a b : Bounds} {x y : ℝ}
    (hx : Contains a x) (hy : Contains b y) : Contains (mulHull a b) (x*y) := by
  apply DiskCovering.Exact.Interval.mul ?_ hx hy
  simp [CheckMul, mulHull]

inductive Expr (n : ℕ) where
  | input (i : Fin n)
  | rational (q : ℚ)
  | add (a b : Expr n)
  | neg (a : Expr n)
  | mul (a b : Expr n)
  | inv (a : Expr n)
  deriving Repr, DecidableEq

variable {n : ℕ}

namespace Expr
instance {k : ℕ} : OfNat (Expr n) k := ⟨rational k⟩
instance : Add (Expr n) := ⟨add⟩
instance : Neg (Expr n) := ⟨neg⟩
instance : Sub (Expr n) := ⟨fun a b => add a (neg b)⟩
instance : Mul (Expr n) := ⟨mul⟩
instance : Inv (Expr n) := ⟨inv⟩
instance : Div (Expr n) := ⟨fun a b => mul a (inv b)⟩

noncomputable def eval (v : Fin n → ℝ) : Expr n → ℝ
  | input i => v i
  | rational q => q
  | add a b => a.eval v + b.eval v
  | neg a => -a.eval v
  | mul a b => a.eval v * b.eval v
  | inv a => (a.eval v)⁻¹

@[simp] theorem eval_input (v : Fin n → ℝ) (i : Fin n) : (input i).eval v = v i := rfl
@[simp] theorem eval_rational (v : Fin n → ℝ) (q : ℚ) : (rational q).eval v = q := rfl
@[simp] theorem eval_nat (v : Fin n → ℝ) (k : ℕ) : (ofNat(k) : Expr n).eval v = k := by
  simp [eval]
@[simp] theorem eval_add (v : Fin n → ℝ) (a b : Expr n) :
    (a+b).eval v = a.eval v+b.eval v := rfl
@[simp] theorem eval_neg (v : Fin n → ℝ) (a : Expr n) :
    (-a).eval v = -a.eval v := rfl
@[simp] theorem eval_sub (v : Fin n → ℝ) (a b : Expr n) :
    (a-b).eval v = a.eval v-b.eval v := by
  change a.eval v + -(b.eval v) = a.eval v - b.eval v
  rw [sub_eq_add_neg]
@[simp] theorem eval_mul (v : Fin n → ℝ) (a b : Expr n) :
    (a*b).eval v = a.eval v*b.eval v := rfl
@[simp] theorem eval_inv (v : Fin n → ℝ) (a : Expr n) :
    a⁻¹.eval v = (a.eval v)⁻¹ := rfl
@[simp] theorem eval_div (v : Fin n → ℝ) (a b : Expr n) :
    (a/b).eval v = a.eval v/b.eval v := by
  change a.eval v * (b.eval v)⁻¹ = a.eval v / b.eval v
  rw [div_eq_mul_inv]

/-- Entirely executable rational arithmetic. A denominator interval crossing
zero is rejected. No real number is evaluated by the program. -/
def enclosure (bounds : Fin n → Bounds) : Expr n → Option Bounds
  | input i => some (bounds i)
  | rational q => some ⟨q,q⟩
  | add a b => do return addHull (← a.enclosure bounds) (← b.enclosure bounds)
  | neg a => do return negHull (← a.enclosure bounds)
  | mul a b => do return mulHull (← a.enclosure bounds) (← b.enclosure bounds)
  | inv a => do
      let b ← a.enclosure bounds
      if 0 < b.lo ∨ b.hi < 0 then return ⟨b.hi⁻¹,b.lo⁻¹⟩ else none

theorem enclosure_sound (e : Expr n) (bounds : Fin n → Bounds) (v : Fin n → ℝ)
    (hv : ∀ i, Contains (bounds i) (v i)) {b : Bounds}
    (hb : e.enclosure bounds = some b) : Contains b (e.eval v) := by
  induction e generalizing b with
  | input i => cases hb; exact hv i
  | rational q => cases hb; exact DiskCovering.Exact.Interval.constant q
  | add a c ha hc =>
    cases h₁ : a.enclosure bounds with
    | none => simp [enclosure,h₁] at hb
    | some x =>
      cases h₂ : c.enclosure bounds with
      | none => simp [enclosure,h₁,h₂] at hb
      | some y =>
        simp [enclosure,h₁,h₂] at hb
        subst b
        exact addHull_sound (ha h₁) (hc h₂)
  | neg a ha =>
    cases h₁ : a.enclosure bounds with
    | none => simp [enclosure,h₁] at hb
    | some x =>
      simp [enclosure,h₁] at hb
      subst b
      exact negHull_sound (ha h₁)
  | mul a c ha hc =>
    cases h₁ : a.enclosure bounds with
    | none => simp [enclosure,h₁] at hb
    | some x =>
      cases h₂ : c.enclosure bounds with
      | none => simp [enclosure,h₁,h₂] at hb
      | some y =>
        simp [enclosure,h₁,h₂] at hb
        subst b
        exact mulHull_sound (ha h₁) (hc h₂)
  | inv a ha =>
    cases h₁ : a.enclosure bounds with
    | none => simp [enclosure,h₁] at hb
    | some x =>
      by_cases hx : 0 < x.lo ∨ x.hi < 0
      · simp [enclosure,h₁,hx] at hb
        subst b
        exact DiskCovering.Exact.Interval.inv ⟨hx,le_rfl,le_rfl⟩ (ha h₁)
      · simp [enclosure,h₁,hx] at hb
end Expr

inductive Relation where
  | positive | nonnegative | nonzero | zero
  deriving Repr, DecidableEq

def Relation.accept : Relation → Bounds → Bool
  | .positive, b => decide (0 < b.lo)
  | .nonnegative, b => decide (0 ≤ b.lo)
  | .nonzero, b => decide (0 < b.lo ∨ b.hi < 0)
  | .zero, b => decide (b.lo = 0 ∧ b.hi = 0)

def Relation.Holds : Relation → ℝ → Prop
  | .positive, x => 0 < x
  | .nonnegative, x => 0 ≤ x
  | .nonzero, x => x ≠ 0
  | .zero, x => x = 0

theorem Relation.accept_sound (r : Relation) {b : Bounds} {x : ℝ}
    (hb : Contains b x) (h : r.accept b = true) : r.Holds x := by
  cases r with
  | positive =>
    have hq : 0 < b.lo := by simpa [accept] using h
    exact (Rat.cast_pos.mpr hq).trans_le hb.1
  | nonnegative =>
    have hq : 0 ≤ b.lo := by simpa [accept] using h
    exact (Rat.cast_nonneg.mpr hq).trans hb.1
  | nonzero => exact DiskCovering.Exact.Interval.ne_zero (by simpa [accept] using h) hb
  | zero =>
    have hq : b.lo = 0 ∧ b.hi = 0 := by simpa [accept] using h
    have hh : 0 ≤ x ∧ x ≤ 0 := by simpa [Contains,hq.1,hq.2] using hb
    exact le_antisymm hh.2 hh.1

structure Formula (n : ℕ) where
  relation : Relation
  expression : Expr n
  deriving Repr, DecidableEq

def Formula.check (f : Formula n) (bounds : Fin n → Bounds) : Bool :=
  match f.expression.enclosure bounds with
  | none => false
  | some b => f.relation.accept b

noncomputable def Formula.Holds (f : Formula n) (v : Fin n → ℝ) : Prop :=
  f.relation.Holds (f.expression.eval v)

theorem Formula.check_sound (f : Formula n) (bounds : Fin n → Bounds) (v : Fin n → ℝ)
    (hv : ∀ i, Contains (bounds i) (v i)) (h : f.check bounds = true) : f.Holds v := by
  cases hb : f.expression.enclosure bounds with
  | none => simp [check,hb] at h
  | some b =>
    exact f.relation.accept_sound (f.expression.enclosure_sound bounds v hv hb)
      (by simpa [check,hb] using h)

end DiskCovering.Exact.Certificate.FiniteChecks

module

public import DiskCovering.N21.Root.Contacts
public import DiskCovering.Geometry.Rod.Triangulation

@[expose] public section

/-! Rational expressions over the same root.  An inverse is admitted only
when its already checked enclosure has a strict nonzero sign. -/

namespace DiskCovering.N21.Upper
open Root.Upper (anchor boundaryNumerator boundaryPoint boundaryPointOf contactPair)
open Geometry.Rod (orient)
open Geometry.Basic (cross dot sqNorm vsub)

inductive RExpr where
  | poly : Root.Expr 36 → RExpr
  | add : RExpr → RExpr → RExpr
  | neg : RExpr → RExpr
  | mul : RExpr → RExpr → RExpr
  | inv : RExpr → RExpr
  deriving DecidableEq, Repr

namespace RExpr
instance : Add RExpr := ⟨.add⟩
instance : Neg RExpr := ⟨.neg⟩
instance : Sub RExpr := ⟨fun p q => .add p (.neg q)⟩
instance : Mul RExpr := ⟨.mul⟩
instance : Div RExpr := ⟨fun p q => .mul p (.inv q)⟩
instance (n : ℕ) : OfNat RExpr n := ⟨.poly (.const n)⟩

noncomputable def eval : RExpr → ℝ
  | .poly p => p.eval Root.exactRoot
  | .add p q => p.eval + q.eval
  | .neg p => -p.eval
  | .mul p q => p.eval * q.eval
  | .inv p => p.eval⁻¹

@[simp] theorem eval_add (p q : RExpr) : (p + q).eval = p.eval + q.eval := rfl
@[simp] theorem eval_sub (p q : RExpr) : (p - q).eval = p.eval - q.eval := rfl
@[simp] theorem eval_mul (p q : RExpr) : (p * q).eval = p.eval * q.eval := rfl
@[simp] theorem eval_div (p q : RExpr) : (p / q).eval = p.eval / q.eval := rfl
@[simp] theorem eval_neg (p : RExpr) : (-p).eval = -p.eval := rfl
@[simp] theorem eval_ofNat (k : ℕ) : (ofNat(k) : RExpr).eval = (k : ℝ) := by
  change ((k : ℚ) : ℝ) = (k : ℝ)
  simp only [Rat.cast_natCast]

def enclose : RExpr → Option Exact.Interval.Bounds
  | .poly p => some p.enclose
  | .add p q => do
      let a ← p.enclose
      let b ← q.enclose
      return Exact.Interval.addBounds a b
  | .neg p => do
      let a ← p.enclose
      return Exact.Interval.negBounds a
  | .mul p q => do
      let a ← p.enclose
      let b ← q.enclose
      return Exact.Interval.mulBounds a b
  | .inv p => do
      let a ← p.enclose
      if 0 < a.lo ∨ a.hi < 0 then return ⟨a.hi⁻¹, a.lo⁻¹⟩ else none

theorem enclose_sound (p : RExpr) {a : Exact.Interval.Bounds} (h : p.enclose = some a) :
    Exact.Interval.Contains a p.eval := by
  induction p generalizing a with
  | poly p =>
      simp only [enclose, Option.some.injEq] at h
      subst a
      exact p.enclose_sound
  | add p q hp hq =>
      cases ha : p.enclose with
      | none => simp [enclose, ha] at h
      | some b =>
        cases hb : q.enclose with
        | none => simp [enclose, ha, hb] at h
        | some c =>
          simp only [enclose, ha, hb, Option.bind_eq_bind, Option.bind_some,
            Option.pure_def, Option.some.injEq] at h
          subst a
          exact Exact.Interval.addBounds_contains (hp ha) (hq hb)
  | neg p hp =>
      cases ha : p.enclose with
      | none => simp [enclose, ha] at h
      | some b =>
          simp only [enclose, ha, Option.bind_eq_bind, Option.bind_some,
            Option.pure_def, Option.some.injEq] at h
          subst a
          exact Exact.Interval.negBounds_contains (hp ha)
  | mul p q hp hq =>
      cases ha : p.enclose with
      | none => simp [enclose, ha] at h
      | some b =>
        cases hb : q.enclose with
        | none => simp [enclose, ha, hb] at h
        | some c =>
          simp only [enclose, ha, hb, Option.bind_eq_bind, Option.bind_some,
            Option.pure_def, Option.some.injEq] at h
          subst a
          exact Exact.Interval.mulBounds_contains (hp ha) (hq hb)
  | inv p hp =>
      cases ha : p.enclose with
      | none => simp [enclose, ha] at h
      | some b =>
          by_cases hs : 0 < b.lo ∨ b.hi < 0
          · simp only [enclose, ha, Option.bind_eq_bind, Option.bind_some,
              Option.pure_def, ite_eq_left hs, Option.some.injEq] at h
            subst a
            exact Exact.Interval.inv ⟨hs, le_rfl, le_rfl⟩ (hp ha)
          · simp [enclose, ha, hs] at h

def positive (p : RExpr) : Bool :=
  match p.enclose with
  | none => false
  | some a => decide (0 < a.lo)

theorem positive_sound {p : RExpr} (h : p.positive = true) : 0 < p.eval := by
  cases ha : p.enclose with
  | none => simp [positive, ha] at h
  | some a =>
      have hlo : 0 < a.lo := of_decide_eq_true (by simpa [positive, ha] using h)
      exact (by exact_mod_cast hlo : (0 : ℝ) < (a.lo : ℝ)).trans_le (p.enclose_sound ha).1

end RExpr

abbrev RPoint := RExpr × RExpr
def rpoint (p : Root.EPoint) : RPoint := (.poly p.1, .poly p.2)
noncomputable def pointValue (p : RPoint) : Point := (p.1.eval, p.2.eval)

def rsub (p q : RPoint) : RPoint := (p.1 - q.1, p.2 - q.2)
def rcross (p q : RPoint) : RExpr := p.1 * q.2 - p.2 * q.1
def rorient (a b c : RPoint) : RExpr := rcross (rsub b a) (rsub c a)

def anchorExpr (j : Fin 13) : RPoint :=
  if j = 0 then (1, 0) else
  let a := Root.centerExpr (contactPair j 0)
  let b := Root.centerExpr (contactPair j 1)
  let aa := Root.Expr.const (1 / 2) * (1 + Root.dot a a - Root.Expr.sq Root.radiusExpr)
  let bb := Root.Expr.const (1 / 2) * (1 + Root.dot b b - Root.Expr.sq Root.radiusExpr)
  let d := RExpr.poly (Root.cross a b)
  (.poly (aa * b.2 - bb * a.2) / d, .poly (a.1 * bb - b.1 * aa) / d)

theorem anchorExpr_value (j : Fin 13) : pointValue (anchorExpr j) = anchor j := by
  by_cases hj : j = 0
  · subst j
    simp [anchorExpr, anchor, pointValue]
  · simp only [anchorExpr, anchor, ite_eq_right hj]
    apply Prod.ext <;>
      dsimp [pointValue, RExpr.eval, Root.Expr.eval, Root.dot, Root.cross,
        Root.Expr.sq, Root.radiusExpr, boundaryPoint, boundaryPointOf, boundaryNumerator,
        centers, Root.centers, Root.centersAt, sqNorm, Geometry.Basic.cross, radius, Root.radius] <;> norm_num <;> ring

theorem rorient_value (a b c : RPoint) :
    (rorient a b c).eval = orient (pointValue a) (pointValue b) (pointValue c) := by
  simp [rorient, rcross, rsub, RExpr.eval, pointValue, orient,
    Geometry.Basic.cross, vsub, sub_eq_add_neg]

end DiskCovering.N21.Upper

module

public import DiskCovering.N21.Root.Actual
public import DiskCovering.Exact.Interval.IntervalArithmetic

@[expose] public section

namespace DiskCovering.N21.Root

namespace Expr

variable {n : ℕ} (p q : Expr n) (x : Fin n → ℝ)

@[simp] theorem eval_add : (p + q).eval x = p.eval x + q.eval x := rfl
@[simp] theorem eval_sub : (p - q).eval x = p.eval x - q.eval x := rfl
@[simp] theorem eval_mul : (p * q).eval x = p.eval x * q.eval x := rfl
@[simp] theorem eval_neg : (-p).eval x = -p.eval x := rfl
@[simp] theorem eval_ofNat (k : ℕ) : (ofNat(k) : Expr n).eval x = (k : ℝ) := by
  change ((k : ℚ) : ℝ) = (k : ℝ)
  simp only [Rat.cast_natCast]

end Expr

def inputBounds (i : Fin 36) : Exact.Interval.Bounds :=
  ⟨seed i - boxRadius, seed i + boxRadius⟩

def Expr.enclose : Expr 36 → Exact.Interval.Bounds
  | .const q => Exact.Interval.pointBounds q
  | .var i => inputBounds i
  | .add p q => Exact.Interval.addBounds (Expr.enclose p) (Expr.enclose q)
  | .neg p => Exact.Interval.negBounds (Expr.enclose p)
  | .mul p q => Exact.Interval.mulBounds (Expr.enclose p) (Expr.enclose q)

abbrev _root_.DiskCovering.Exact.Root.PolynomialExpr.Expr.enclose (p : Expr 36) : Exact.Interval.Bounds :=
  Expr.enclose p

theorem inputBounds_contains (i : Fin 36) :
    Exact.Interval.Contains (inputBounds i) (exactRoot i) := by
  have hi := abs_le.mp (coordinate_bound exactRoot_spec i)
  constructor
  · change ((seed i - boxRadius : ℚ) : ℝ) ≤ exactRoot i
    push_cast
    linarith
  · change exactRoot i ≤ ((seed i + boxRadius : ℚ) : ℝ)
    push_cast
    linarith

theorem Expr.enclose_sound (p : Expr 36) :
    Exact.Interval.Contains p.enclose (p.eval exactRoot) := by
  induction p with
  | const q => exact Exact.Interval.constant q
  | var i => exact inputBounds_contains i
  | add p q hp hq => exact Exact.Interval.addBounds_contains hp hq
  | neg p hp => exact Exact.Interval.negBounds_contains hp
  | mul p q hp hq => exact Exact.Interval.mulBounds_contains hp hq

abbrev _root_.DiskCovering.Exact.Root.PolynomialExpr.Expr.enclose_sound (p : Expr 36) :
    Exact.Interval.Contains p.enclose (p.eval exactRoot) :=
  Expr.enclose_sound p

theorem Expr.eval_positive {p : Expr 36} (h : 0 < p.enclose.lo) :
    0 < p.eval exactRoot :=
  (by exact_mod_cast h : (0 : ℝ) < (p.enclose.lo : ℝ)).trans_le p.enclose_sound.1

theorem Expr.eval_negative {p : Expr 36} (h : p.enclose.hi < 0) :
    p.eval exactRoot < 0 :=
  p.enclose_sound.2.trans_lt (by exact_mod_cast h)

theorem Expr.eval_nonzero {p : Expr 36} (h : 0 < p.enclose.lo ∨ p.enclose.hi < 0) :
    p.eval exactRoot ≠ 0 := Exact.Interval.ne_zero h p.enclose_sound

end DiskCovering.N21.Root

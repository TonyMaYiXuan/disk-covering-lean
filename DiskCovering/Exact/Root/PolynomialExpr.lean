module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Rational polynomial expressions.  The expression, its formal derivative,
and its rational evaluation are all ordinary Lean data and pure functions. -/

namespace DiskCovering.Exact.Root.PolynomialExpr

inductive Expr (n : ℕ) where
  | const : ℚ → Expr n
  | var : Fin n → Expr n
  | add : Expr n → Expr n → Expr n
  | neg : Expr n → Expr n
  | mul : Expr n → Expr n → Expr n
  deriving DecidableEq, Repr

namespace Expr

variable {n : ℕ} {R : Type*} [Field R]

instance : Add (Expr n) := ⟨Expr.add⟩
instance : Neg (Expr n) := ⟨Expr.neg⟩
instance : Sub (Expr n) := ⟨fun p q => .add p (.neg q)⟩
instance : Mul (Expr n) := ⟨Expr.mul⟩
instance (k : ℕ) : OfNat (Expr n) k := ⟨.const k⟩

def eval : Expr n → (Fin n → R) → R
  | .const q, _ => q
  | .var i, x => x i
  | .add p q, x => eval p x + eval q x
  | .neg p, x => -eval p x
  | .mul p q, x => eval p x * eval q x

/-- Formal polynomial partial differentiation, including repeated variables. -/
def partialDerivative (j : Fin n) : Expr n → Expr n
  | .const _ => 0
  | .var i => if i = j then 1 else 0
  | .add p q => partialDerivative j p + partialDerivative j q
  | .neg p => -partialDerivative j p
  | .mul p q => partialDerivative j p * q + p * partialDerivative j q

def sq (p : Expr n) : Expr n := p * p

@[simp] theorem eval_cast (p : Expr n) (x : Fin n → ℚ) :
    eval p (fun i => (x i : ℝ)) = ((eval p x : ℚ) : ℝ) := by
  induction p with
  | const q => rfl
  | var i => rfl
  | add p q hp hq => simp [eval, hp, hq]
  | neg p hp => simp [eval, hp]
  | mul p q hp hq => simp [eval, hp, hq]

end Expr
end DiskCovering.Exact.Root.PolynomialExpr

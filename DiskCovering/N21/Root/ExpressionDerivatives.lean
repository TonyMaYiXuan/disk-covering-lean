module

public import DiskCovering.N21.Root.Expression

@[expose] public section

/-! Algebra of the original formal derivative, before any actual input is
instantiated.  These rewrite rules preserve the original expression syntax. -/

namespace DiskCovering.N21.Root.Expr
variable {n : ℕ} (i j : Fin n) (p q : Expr n)

@[simp] theorem partial_add :
    partialDerivative i (p + q) = partialDerivative i p + partialDerivative i q := rfl
@[simp] theorem partial_sub :
    partialDerivative i (p - q) = partialDerivative i p - partialDerivative i q := rfl
@[simp] theorem partial_neg :
    partialDerivative i (-p) = -partialDerivative i p := rfl
@[simp] theorem partial_mul :
    partialDerivative i (p * q) = partialDerivative i p * q + p * partialDerivative i q := rfl
@[simp] theorem partial_ofNat (k : ℕ) :
    partialDerivative i (ofNat(k) : Expr n) = 0 := rfl
@[simp] theorem partial_const (a : ℚ) : partialDerivative i (Expr.const a) = 0 := rfl
@[simp] theorem partial_var :
    partialDerivative i (Expr.var j) = if j = i then 1 else 0 := rfl

@[simp] theorem eval_const (a : ℚ) (x : Fin n → ℝ) :
    (Expr.const a).eval x = (a : ℝ) := rfl
@[simp] theorem eval_var (x : Fin n → ℝ) : (Expr.var i).eval x = x i := rfl

end DiskCovering.N21.Root.Expr

module

public import DiskCovering.Exact.Root.PolynomialExpr
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

namespace DiskCovering.N24.Root

export DiskCovering.PolynomialExpr (Expr)

namespace Expr

export DiskCovering.PolynomialExpr.Expr (
  const
  var
  add
  neg
  mul
  eval
  partialDerivative
  sq
  eval_cast
)

variable {n : ℕ}

def sumNode (a b : Expr n) : Expr n :=
  if a = .const 0 then b else if b = .const 0 then a else .add a b

def productNode (a b : Expr n) : Expr n :=
  if a = .const 0 ∨ b = .const 0 then .const 0
  else if a = .const 1 then b else if b = .const 1 then a else .mul a b

def clean : Expr n → Expr n
  | .const q => .const q
  | .var i => .var i
  | .add a b => sumNode (clean a) (clean b)
  | .neg a => if clean a = .const 0 then .const 0 else .neg (clean a)
  | .mul a b => productNode (clean a) (clean b)

private theorem eval_sumNode {R : Type*} [Field R] (a b : Expr n) (x : Fin n → R) :
    eval (sumNode a b) x = eval a x + eval b x := by
  by_cases ha : a = .const 0
  · subst a; simp [sumNode,eval]
  · by_cases hb : b = .const 0
    · subst b; simp [sumNode,ha,eval]
    · simp [sumNode,ha,hb,eval]

private theorem eval_productNode {R : Type*} [Field R] (a b : Expr n) (x : Fin n → R) :
    eval (productNode a b) x = eval a x * eval b x := by
  by_cases ha : a = .const 0
  · subst a; simp [productNode,eval]
  · by_cases hb : b = .const 0
    · subst b; simp [productNode,eval]
    · by_cases ha' : a = .const 1
      · subst a; simp [productNode,hb,eval]
      · by_cases hb' : b = .const 1
        · subst b; simp [productNode,ha,ha',eval]
        · simp [productNode,ha,hb,ha',hb',eval]

@[simp] theorem clean_eval {R : Type*} [Field R] (p : Expr n) (x : Fin n → R) :
    eval (clean p) x = eval p x := by
  induction p with
  | const _ => rfl
  | var _ => rfl
  | add a b ha hb =>
    change eval (sumNode (clean a) (clean b)) x = eval a x + eval b x
    rw [eval_sumNode,ha,hb]
  | mul a b ha hb =>
    change eval (productNode (clean a) (clean b)) x = eval a x * eval b x
    rw [eval_productNode,ha,hb]
  | neg a ha =>
    by_cases h : clean a = .const 0
    · have z : eval a x = 0 := by rw [← ha,h]; simp [eval]
      simp [clean,h,eval,z]
    · simp [clean,h,eval,ha]

theorem coordinate_derivative (p : Expr n) (j : Fin n) (x : Fin n → ℝ) :
    HasDerivAt (fun u : ℝ => eval p (Function.update x j u))
      (eval (partialDerivative j p) x) (x j) := by
  induction p with
  | const q => simpa [eval, partialDerivative] using hasDerivAt_const (x j) (q : ℝ)
  | var i =>
      by_cases h : i = j
      · subst i
        simpa [eval, partialDerivative] using hasDerivAt_id' (x j)
      · simpa [eval, partialDerivative, h, Function.update_of_ne] using
          hasDerivAt_const (x j) (x i)
  | add a b ha hb =>
      exact HasDerivAt.add ha hb
  | neg a ha =>
      exact HasDerivAt.neg ha
  | mul a b ha hb =>
      have h := HasDerivAt.mul ha hb
      rw [Function.update_eq_self] at h
      exact h

end Expr
end DiskCovering.N24.Root

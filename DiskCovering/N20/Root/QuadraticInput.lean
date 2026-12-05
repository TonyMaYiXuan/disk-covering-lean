module

public import DiskCovering.Basic
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

/-! Sparse quadratic input language for the actual N20 equilibrium system.
The data are separate from the geometric equivalence and root certificates. -/
namespace DiskCovering.N20.Root.Quadratic

def sum {α R : Type*} [Zero R] [Add R] (f : α → R) : List α → R
  | [] => 0
  | a :: as => f a + sum f as

structure LinearTerm (n : ℕ) where
  coefficient : ℚ
  index : Fin n
  deriving Repr, DecidableEq

structure QuadraticTerm (n : ℕ) where
  coefficient : ℚ
  left : Fin n
  right : Fin n
  deriving Repr, DecidableEq

structure Polynomial (n : ℕ) where
  constant : ℚ
  linear : List (LinearTerm n)
  quadratic : List (QuadraticTerm n)
  deriving Repr, DecidableEq

variable {n : ℕ}

def LinearTerm.evalRat (t : LinearTerm n) (x : Fin n → ℚ) : ℚ :=
  t.coefficient * x t.index
noncomputable def LinearTerm.eval (t : LinearTerm n) (x : Fin n → ℝ) : ℝ :=
  (t.coefficient : ℝ) * x t.index
def LinearTerm.partialRat (t : LinearTerm n) (j : Fin n) : ℚ :=
  if j = t.index then t.coefficient else 0
noncomputable def LinearTerm.partial (t : LinearTerm n) (j : Fin n) : ℝ :=
  if j = t.index then (t.coefficient : ℝ) else 0

def QuadraticTerm.evalRat (t : QuadraticTerm n) (x : Fin n → ℚ) : ℚ :=
  t.coefficient * x t.left * x t.right
noncomputable def QuadraticTerm.eval (t : QuadraticTerm n) (x : Fin n → ℝ) : ℝ :=
  (t.coefficient : ℝ) * x t.left * x t.right
def QuadraticTerm.partialRat (t : QuadraticTerm n) (m : Fin n → ℚ) (j : Fin n) : ℚ :=
  (if j = t.left then t.coefficient * m t.right else 0) +
  (if j = t.right then t.coefficient * m t.left else 0)
noncomputable def QuadraticTerm.partial (t : QuadraticTerm n) (m : Fin n → ℝ) (j : Fin n) : ℝ :=
  (if j = t.left then (t.coefficient : ℝ) * m t.right else 0) +
  (if j = t.right then (t.coefficient : ℝ) * m t.left else 0)
noncomputable def QuadraticTerm.remainder (t : QuadraticTerm n) (m x y : Fin n → ℝ) : ℝ :=
  (t.coefficient : ℝ) *
    ((x t.left - m t.left) * (x t.right - y t.right) +
      (y t.right - m t.right) * (x t.left - y t.left))
def QuadraticTerm.curvature (t : QuadraticTerm n) : ℚ := 2 * |t.coefficient|

def Polynomial.evalRat (p : Polynomial n) (x : Fin n → ℚ) : ℚ :=
  p.constant + sum (fun t => t.evalRat x) p.linear +
    sum (fun t => t.evalRat x) p.quadratic
noncomputable def Polynomial.eval (p : Polynomial n) (x : Fin n → ℝ) : ℝ :=
  (p.constant : ℝ) + sum (fun t => t.eval x) p.linear +
    sum (fun t => t.eval x) p.quadratic
def Polynomial.partialRat (p : Polynomial n) (m : Fin n → ℚ) (j : Fin n) : ℚ :=
  sum (fun t => t.partialRat j) p.linear + sum (fun t => t.partialRat m j) p.quadratic
noncomputable def Polynomial.partial (p : Polynomial n) (m : Fin n → ℝ) (j : Fin n) : ℝ :=
  sum (fun t => t.partial j) p.linear + sum (fun t => t.partial m j) p.quadratic
noncomputable def Polynomial.remainder (p : Polynomial n) (m x y : Fin n → ℝ) : ℝ :=
  sum (fun t => t.remainder m x y) p.quadratic
def Polynomial.curvature (p : Polynomial n) : ℚ :=
  sum QuadraticTerm.curvature p.quadratic

end DiskCovering.N20.Root.Quadratic

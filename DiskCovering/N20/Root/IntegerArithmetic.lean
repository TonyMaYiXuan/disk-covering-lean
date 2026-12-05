module

public import DiskCovering.N20.Root.IntegralCoefficients
public import DiskCovering.Exact.Matrix.SparseAccum
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Integer arithmetic for the existing rational sparse language.  Coefficient
numerators are read from the same input; integrality is an explicit premise. -/
namespace DiskCovering.N20.Root.IntegerArithmetic

open Quadratic

def valueNumerator {n : ℕ} (p : Polynomial n) (x : Fin n → ℤ) (q : ℤ) : ℤ :=
  p.constant.num * q^2 +
    (p.linear.map (fun t => t.coefficient.num * x t.index * q)).sum +
    (p.quadratic.map (fun t => t.coefficient.num * x t.left * x t.right)).sum

def partialNumerator {n : ℕ} (p : Polynomial n) (x : Fin n → ℤ)
    (q : ℤ) (j : Fin n) : ℤ :=
  (p.linear.map (fun t => if j = t.index then t.coefficient.num * q else 0)).sum +
    (p.quadratic.map (fun t => t.coefficient.num *
      ((if j = t.left then x t.right else 0) +
       (if j = t.right then x t.left else 0)))).sum

def curvatureNumerator {n : ℕ} (p : Polynomial n) : ℤ :=
  2 * (p.quadratic.map (fun t => |t.coefficient.num|)).sum

def derivativeTerms {n : ℕ} (p : Polynomial n) (x : Fin n → ℤ)
    (q w : ℤ) : List (ℕ × ℤ) :=
  (p.linear.map fun t => (t.index.val, w * t.coefficient.num * q)) ++
  (p.quadratic.flatMap fun t =>
    [(t.left.val, w * t.coefficient.num * x t.right),
     (t.right.val, w * t.coefficient.num * x t.left)])

theorem integral_parts {n : ℕ} (p : Polynomial n) :
    p.integral = true ↔ p.constant.den = 1 ∧
      (∀ t ∈ p.linear, t.coefficient.den = 1) ∧
      ∀ t ∈ p.quadratic, t.coefficient.den = 1 := by
  simp [Polynomial.integral, List.all_eq_true, and_assoc]

end DiskCovering.N20.Root.IntegerArithmetic

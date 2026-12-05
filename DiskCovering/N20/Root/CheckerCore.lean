module

public import DiskCovering.N20.Root.Quadratic
public import Mathlib.Data.Rat.BigOperators

@[expose] public section

/-! Pure rational certificate diagnostics and their real-valued semantics.
This module does not assert the check passes or a root exists. -/
namespace DiskCovering.N20.Root.Checker

open scoped BigOperators Matrix
open Quadratic

def freezeVector {n : ℕ} (f : Fin n → ℚ) : Fin n → ℚ :=
  let a := Array.ofFn f
  fun i => a[i.val]'(by simp [a])

@[simp] theorem freezeVector_eq {n : ℕ} (f : Fin n → ℚ) : freezeVector f = f := by
  funext i
  simp [freezeVector]

def freezeMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  let a := Array.ofFn (fun i : Fin n => Array.ofFn (M i))
  fun i j =>
    let row := a[i.val]'(by simp [a])
    row[j.val]'(by simp [row, a])

@[simp] theorem freezeMatrix_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) :
    freezeMatrix M = M := by
  funext i j
  simp [freezeMatrix]

structure Certificate (n : ℕ) where
  polynomials : Fin n → Polynomial n
  midpoint : Fin n → ℚ
  inverse : Matrix (Fin n) (Fin n) ℚ
  radius : ℚ

structure Diagnostics (n : ℕ) where
  correction : Fin n → ℚ
  budget : Fin n → ℚ

def diagnostics {n : ℕ} (c : Certificate n) : Diagnostics n :=
  let m := freezeVector c.midpoint
  let Y := freezeMatrix c.inverse
  let f := freezeVector (fun i => (c.polynomials i).evalRat m)
  let J := freezeMatrix (fun i j => (c.polynomials i).partialRat m j)
  let E := freezeMatrix (1 - Y * J)
  let D := freezeVector (fun i => (c.polynomials i).curvature)
  let correction := freezeVector (Y *ᵥ f)
  let budget := freezeVector (fun i => (∑ j, |E i j|) +
    c.radius * (∑ j, |Y i j| * D j))
  ⟨correction, budget⟩

def check {n : ℕ} (c : Certificate n) : Bool :=
  let d := diagnostics c
  decide (0 < c.radius ∧ ∀ i,
    |d.correction i| ≤ c.radius / 2 ∧ d.budget i ≤ 1 / 2)

noncomputable def center {n : ℕ} (c : Certificate n) : Fin n → ℝ := fun i => (c.midpoint i : ℝ)
noncomputable def preconditioner {n : ℕ} (c : Certificate n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (c.inverse i j : ℝ)

theorem diagnostics_correction {n : ℕ} (c : Certificate n) (i : Fin n) :
    ((diagnostics c).correction i : ℝ) =
      (preconditioner c *ᵥ evaluate c.polynomials (center c)) i := by
  simp only [diagnostics, freezeVector_eq, freezeMatrix_eq, preconditioner,
    Matrix.mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul, evaluate]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  exact ((c.polynomials j).eval_cast c.midpoint).symm

theorem diagnostics_budget {n : ℕ} (c : Certificate n) (i : Fin n) :
    ((diagnostics c).budget i : ℝ) =
      (∑ j, |(1-preconditioner c * jacobian c.polynomials (center c)) i j|) +
        (c.radius : ℝ) * (∑ j, |preconditioner c i j| * ((c.polynomials j).curvature : ℝ)) := by
  simp [diagnostics, freezeVector_eq, freezeMatrix_eq, preconditioner,
    Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply, Rat.cast_sum,
    Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_abs, jacobian]
  simp only [apply_ite, Rat.cast_one, Rat.cast_zero]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have hfreeze : freezeMatrix (fun a b => (c.polynomials a).partialRat c.midpoint b) k j =
      (c.polynomials k).partialRat c.midpoint j := by
    exact congrFun (congrFun (freezeMatrix_eq _) k) j
  rw [hfreeze]
  congr 1
  exact ((c.polynomials k).partial_cast c.midpoint j).symm

end DiskCovering.N20.Root.Checker

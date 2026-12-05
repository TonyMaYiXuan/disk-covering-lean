module

public import DiskCovering.N17.Root.Certificate

@[expose] public section

/-! An execution cache for the rational root certificate.  Each entry is
materialized from the existing matrix; the theorem below transports the
complete check back to its original conditions. -/

namespace DiskCovering.N17.Root.Certificate

open scoped BigOperators Matrix

variable {n : ℕ}

def checkCached (a : Data n) : Bool :=
  let inverseRows := Array.ofFn fun i : Fin n => Array.ofFn fun j : Fin n => a.inverse i j
  let jacobianRows := Array.ofFn fun i : Fin n => Array.ofFn fun j : Fin n => jacobian a i j
  let Y : Matrix (Fin n) (Fin n) ℚ := fun i j =>
    (inverseRows[i.val]'(by simp [inverseRows, i.isLt]))[j.val]'(by
      simp [inverseRows, j.isLt])
  let J : Matrix (Fin n) (Fin n) ℚ := fun i j =>
    (jacobianRows[i.val]'(by simp [jacobianRows, i.isLt]))[j.val]'(by
      simp [jacobianRows, j.isLt])
  decide (
    0 ≤ a.radius ∧
    200000 * a.radius ≤ 1 / 4 ∧
    (∀ i, ∑ j, |Y i j| ≤ 100) ∧
    (∀ i, ∑ j, |(1 - Y * J) i j| ≤ 1 / 4) ∧
    (∀ i, ∑ j, |(1 - J * Y) i j| ≤ 1 / 4) ∧
    (∀ i, SparseQuadratic.mass (a.rows i).quadratic ≤ 1000) ∧
    (∀ i, |SparseQuadratic.eval (a.rows i) a.center| ≤ a.radius / 200))

theorem checkCached_eq (a : Data n) : checkCached a = check a := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkCached, check, decide_eq_true_eq, Conditions, leftResidual,
    rightResidual, Array.getElem_ofFn]
  constructor
  · intro h
    exact decide_eq_true h
  · intro h
    exact of_decide_eq_true h

end DiskCovering.N17.Root.Certificate

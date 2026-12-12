module

public import DiskCovering.Energy.Graph.IntervalMatrixPositive
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks

@[expose] public section

namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Upper.StressBlocks.MatrixResidual

open scoped BigOperators Matrix
open Exact.Interval

def enclosure {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℚ)
    (a : Matrix (Fin n) (Fin n) Bounds) (i j : Fin n) : Bounds :=
  subBounds (pointBounds (if i = j then 1 else 0))
    (Energy.Graph.IntervalMatrixPositive.productBounds (fun i k => pointBounds (Y i k)) a i j)

def test {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℚ)
    (a : Matrix (Fin n) (Fin n) Bounds) (eps : ℚ) (i j : Fin n) : Bool :=
  decide (absUpper (enclosure Y a i j) ≤ eps)

theorem contains {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℚ)
    {a : Matrix (Fin n) (Fin n) Bounds} {A : Matrix (Fin n) (Fin n) ℝ}
    (ha : ∀ i j, Contains (a i j) (A i j)) (i j : Fin n) :
    Contains (enclosure Y a i j)
      ((1 - (Matrix.of fun i j => (Y i j : ℝ)) * A) i j) := by
  have h := Energy.Graph.IntervalMatrixPositive.productBounds_contains
    (fun i k => pointBounds_contains (Y i k)) ha i j
  have one : Contains (pointBounds (if i = j then 1 else 0))
      ((1 : Matrix (Fin n) (Fin n) ℝ) i j) := by
    by_cases hij : i = j
    · subst j
      simpa [Matrix.one_apply] using (pointBounds_contains 1)
    · simpa [Matrix.one_apply, hij] using (pointBounds_contains 0)
  exact subBounds_contains one h

theorem sound {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℚ)
    {a : Matrix (Fin n) (Fin n) Bounds} {A : Matrix (Fin n) (Fin n) ℝ}
    (ha : ∀ i j, Contains (a i j) (A i j)) {eps : ℚ} (i j : Fin n)
    (h : test Y a eps i j = true) :
    |(1 - (Matrix.of fun i j => (Y i j : ℝ)) * A) i j| ≤ (eps : ℝ) := by
  have hq : absUpper (enclosure Y a i j) ≤ eps := of_decide_eq_true h
  exact (absUpper_sound (contains Y ha i j)).trans (by exact_mod_cast hq)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Upper.StressBlocks.MatrixResidual

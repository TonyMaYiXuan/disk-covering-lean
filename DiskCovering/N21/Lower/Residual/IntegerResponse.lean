module

public import DiskCovering.N21.Lower.Residual.Certificate

@[expose] public section

/-! Fixed-denominator accumulation shared by the B13 and B14 consumers.
All finite sums are carried out in integers first. The identities below
recover the original rational network and homogeneous Taylor matrix for
arbitrary weights, pairs and coefficients; no actual table is expanded. -/
namespace DiskCovering.N21.Residual.IntegerResponse
open scoped BigOperators

def natEdgeMatrix {n e : ℕ} (edges : Fin e → Fin n × Fin n)
    (weight : Fin e → ℕ) (i j : Fin n) : ℕ :=
  ∑ k, if (edges k).1 ≠ (edges k).2 then
    (if (edges k).1 = i ∧ (edges k).2 = j then weight k else 0) +
    (if (edges k).1 = j ∧ (edges k).2 = i then weight k else 0)
  else 0

theorem edgeMatrix_nat_div {n e : ℕ} (edges : Fin e → Fin n × Fin n)
    (weight : Fin e → ℕ) (denominator : ℚ) :
    Network.edgeMatrix edges (fun k => (weight k : ℚ) / denominator) =
      fun i j => (natEdgeMatrix edges weight i j : ℚ) / denominator := by
  funext i j
  simp only [Network.edgeMatrix, natEdgeMatrix, Nat.cast_sum]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> push_cast <;> ring

def matrixNumerator {n e : ℕ} (weights : Fin e → ℕ)
    (coefficients : Fin e → Fin n → Fin n → ℤ) (i j : Fin n) : ℤ :=
  ∑ k, (weights k : ℤ) * coefficients k i j

/-- Materialize integer dot products and their rational scaling as a
concrete array. Actual Boolean consumers bind this value before handing
its reader to another checker; a function-valued definition can otherwise
be eta-expanded by the compiler and rebuild a supposed cache. -/
def matrixArray {n e : ℕ} (weights : Fin e → ℕ)
    (coefficients : Fin e → Fin n → Fin n → ℤ) (denominator : ℚ) :
    Array (Array ℚ) :=
  IntervalMatrixPositive.matrixData
    (fun i j => (matrixNumerator weights coefficients i j : ℚ) / denominator)

def matrix {n e : ℕ} (weights : Fin e → ℕ)
    (coefficients : Fin e → Fin n → Fin n → ℤ) (denominator : ℚ) :
    Network.Mat n :=
  IntervalMatrixPositive.matrixRead 0 (matrixArray weights coefficients denominator)

theorem matrixArray_read {n e : ℕ} (weights : Fin e → ℕ)
    (coefficients : Fin e → Fin n → Fin n → ℤ) (denominator : ℚ) (i j : Fin n) :
    IntervalMatrixPositive.matrixRead 0
      (matrixArray weights coefficients denominator) i j =
      (matrixNumerator weights coefficients i j : ℚ) / denominator := by
  simp only [matrixArray, IntervalMatrixPositive.matrixRead_matrixData]

theorem matrix_read {n e : ℕ} (weights : Fin e → ℕ)
    (coefficients : Fin e → Fin n → Fin n → ℤ) (denominator : ℚ) (i j : Fin n) :
    matrix weights coefficients denominator i j =
      (matrixNumerator weights coefficients i j : ℚ) / denominator := by
  exact matrixArray_read weights coefficients denominator i j

theorem matrix_eq_lowerMatrix {n a e : ℕ} (d : AngleEnergy.Data n a e)
    (weights : Fin e → ℕ) (coefficients : Fin e → Fin n → Fin n → ℤ)
    (weightDenominator coefficientDenominator : ℚ)
    (hw : ∀ k, d.weights k = (weights k : ℚ) / weightDenominator)
    (hc : ∀ k i j, (d.terms k).lower i j =
      (coefficients k i j : ℚ) / coefficientDenominator) :
    matrix weights coefficients (weightDenominator * coefficientDenominator) =
      AngleEnergy.lowerMatrix d := by
  funext i j
  simp only [matrix_read, matrixNumerator, Int.cast_sum, Int.cast_mul,
    Int.cast_natCast, AngleEnergy.lowerMatrix, hw, hc]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  simp only [div_mul_div_comm]

end DiskCovering.N21.Residual.IntegerResponse

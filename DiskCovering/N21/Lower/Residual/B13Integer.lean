module

public import DiskCovering.N21.Lower.Residual.B13Aggregate

@[expose] public section

/-! Integer arithmetic for the actual B13 coefficient gates. This does not
alter the Taylor expansion or the whole closed domain. Separators retain
the original 10^-5 margin; true ears retain their original 10^-6 margin. -/
namespace DiskCovering.N21.Lower.Residual.B13Integer
open scoped BigOperators
open DiskCovering.N21.Lower.Residual.B13SeparatorData

abbrev coefficient := DiskCovering.N21.Lower.Residual.B13Aggregate.coefficient

def matrixArray (nums : Fin 78 → ℕ) : Array (Array ℚ) :=
  let computed := DiskCovering.N21.Lower.Residual.B13Aggregate.values nums
  Energy.Graph.IntervalMatrixPositive.matrixData (fun i j : Fin 13 =>
    (computed.getD (DiskCovering.N21.Lower.Residual.B13Aggregate.matrixRef i j) 0 : ℚ) /
      10000000000000000000000000000000000)

def matrix (nums : Fin 78 → ℕ) : DiskCovering.N21.Lower.Residual.Network.Mat 13 :=
  Energy.Graph.IntervalMatrixPositive.matrixRead 0 (matrixArray nums)

theorem matrix_read (nums : Fin 78 → ℕ) (i j : Fin 13) :
    matrix nums i j =
      (DiskCovering.N21.Lower.Residual.IntegerResponse.matrixNumerator nums coefficient i j : ℚ) /
        10000000000000000000000000000000000 := by
  simp only [matrix, matrixArray, Energy.Graph.IntervalMatrixPositive.matrixRead_matrixData,
    DiskCovering.N21.Lower.Residual.B13Aggregate.values_read]

theorem matrix_eq (nums : Fin 78 → ℕ) :
    matrix nums = DiskCovering.N21.Lower.Residual.AngleEnergy.lowerMatrix
      (anglesOf (fun k => (nums k : ℚ) / 10000000000000000)) := by
  have he : matrix nums = DiskCovering.N21.Lower.Residual.IntegerResponse.matrix nums coefficient
      10000000000000000000000000000000000 := by
    funext i j
    rw [matrix_read, DiskCovering.N21.Lower.Residual.IntegerResponse.matrix_read]
  rw [he, show (10000000000000000000000000000000000 : ℚ) =
    10000000000000000 * 1000000000000000000 by norm_num]
  refine DiskCovering.N21.Lower.Residual.IntegerResponse.matrix_eq_lowerMatrix
    (anglesOf (fun k => (nums k : ℚ) / 10000000000000000)) nums coefficient
    10000000000000000 1000000000000000000 ?_ ?_
  · intro k
    rfl
  · intro k i j
    rfl

def targetNumerator : ℤ := 690980197160000000000000000000000

def checkCoefficients (nums : Fin 78 → ℕ) : Bool :=
  let computed := DiskCovering.N21.Lower.Residual.B13Aggregate.values nums
  decide (∀ i j : Fin 13, targetNumerator ≤ computed.getD (DiskCovering.N21.Lower.Residual.B13Aggregate.matrixRef i j) 0)

/-- A small arithmetic gate recovers the original rational gate by proof.
The native computation never rebuilds 13×13 sums of 78 rational products. -/
theorem checkCoefficients_sound (nums : Fin 78 → ℕ)
    (h : checkCoefficients nums = true) :
    DiskCovering.N21.Lower.Residual.AngleEnergy.checkCoefficients
      { anglesOf (fun k => (nums k : ℚ) / 10000000000000000) with
        margin := 1 / 100000 } = true := by
  unfold checkCoefficients at h
  dsimp only at h
  rw [decide_eq_true_eq] at h
  have hm : ∀ i j, targetNumerator ≤ DiskCovering.N21.Lower.Residual.IntegerResponse.matrixNumerator nums coefficient i j := by
    intro i j
    rw [← DiskCovering.N21.Lower.Residual.B13Aggregate.values_read]
    exact h i j
  have htarget : U ^ 2 + (1 / 100000 : ℚ) =
      (targetNumerator : ℚ) / 10000000000000000000000000000000000 := by
    norm_num [U, targetNumerator]
  simp only [DiskCovering.N21.Lower.Residual.AngleEnergy.checkCoefficients,
    Energy.Graph.IntervalMatrixPositive.matrixRead_matrixData, decide_eq_true_eq]
  refine ⟨by norm_num, ?_, ?_⟩
  · intro k
    exact div_nonneg (by positivity) (by norm_num)
  · intro i j
    change U ^ 2 + (1 / 100000 : ℚ) ≤
      DiskCovering.N21.Lower.Residual.AngleEnergy.lowerMatrix (anglesOf (fun k => (nums k : ℚ) / 10000000000000000)) i j
    rw [← matrix_eq nums, htarget]
    rw [matrix_read]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hm i j) (by norm_num)

end DiskCovering.N21.Lower.Residual.B13Integer

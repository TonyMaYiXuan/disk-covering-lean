module

public import DiskCovering.N21.Lower.Residual.B14Common
meta import DiskCovering.N21.Lower.Residual.B14Common
public import DiskCovering.N21.Lower.Residual.IntegerResponse
meta import DiskCovering.N21.Lower.Residual.IntegerResponse
public import DiskCovering.N21.Lower.Residual.CappedInteger
meta import DiskCovering.N21.Lower.Residual.CappedInteger

@[expose] public section

namespace DiskCovering.N21.Lower.Residual.B14Common
open Energy.Graph (weightedEnergy)
open scoped BigOperators

/-- The complete physical anchor pair list is checked once. -/
theorem pairs_ordered : ∀ k, (pairs k).1 < (pairs k).2 := by native_decide
theorem pairs_complete : ∀ i j : Fin 14, i < j → ∃! k, pairs k = (i,j) := by
  change ∀ i j : Fin 14, i < j →
    ∃ k : Fin 91, pairs k = (i,j) ∧ ∀ l : Fin 91, pairs l = (i,j) → l = k
  native_decide

set_option maxHeartbeats 0 in
/-- All Taylor identities and complete closed intervals are independent of
which rod source supplied the nonnegative conductances. -/
theorem shape_check : DiskCovering.N21.Lower.Residual.AngleEnergy.checkShape (angles (fun _ => 0)) = true := by
  native_decide

private theorem checkShape_with_weights {n a e : ℕ} (d : DiskCovering.N21.Lower.Residual.AngleEnergy.Data n a e)
    (weights : Fin e → ℚ) :
    DiskCovering.N21.Lower.Residual.AngleEnergy.checkShape { d with weights := weights } = DiskCovering.N21.Lower.Residual.AngleEnergy.checkShape d :=
  rfl

theorem taylor_check (conductance : Fin 91 → ℚ) (hn : ∀ k, 0 ≤ conductance k) :
    DiskCovering.N21.Lower.Residual.AngleEnergy.checkTaylor (angles conductance) = true := by
  apply DiskCovering.N21.Lower.Residual.AngleEnergy.checkTaylor_of_shape (angles conductance) ?_ hn
  have hangles : angles conductance = { angles (fun _ => 0) with weights := conductance } := rfl
  rw [hangles, checkShape_with_weights]
  exact shape_check

/-- Fixed-denominator integer accumulation. This computes the original
homogeneous Taylor matrix without a rational gcd at each summand. -/
def coefficient (k : Fin 91) (i j : Fin 14) : ℤ :=
  (coefficientTable.getD (distance k - 1) #[]).getD (flag k i + flag k j) 0

def matrixNumerator (nums : Fin 91 → ℕ) := DiskCovering.N21.Lower.Residual.IntegerResponse.matrixNumerator nums coefficient

def integerMatrix (nums : Fin 91 → ℕ) : DiskCovering.N21.Lower.Residual.Network.Mat 14 :=
  DiskCovering.N21.Lower.Residual.IntegerResponse.matrix nums coefficient 10000000000000000000000000000000000

theorem integerMatrix_eq (nums : Fin 91 → ℕ) :
    integerMatrix nums = DiskCovering.N21.Lower.Residual.AngleEnergy.lowerMatrix
      (angles (fun k => (nums k : ℚ) / 10000000000000000)) := by
  unfold integerMatrix
  rw [show (10000000000000000000000000000000000 : ℚ) =
      10000000000000000 * 1000000000000000000 by norm_num]
  refine DiskCovering.N21.Lower.Residual.IntegerResponse.matrix_eq_lowerMatrix
    (angles (fun k => (nums k : ℚ) / 10000000000000000)) nums coefficient
    10000000000000000 1000000000000000000 ?_ ?_
  · intro k
    rfl
  · intro k i j
    rfl

/-- The fixed Taylor coefficient basis is constructed once per process,
not inside a group's matrix dot products or a capped-vertex loop. -/
def coefficientData : Array (Array (Array ℤ)) :=
  Array.ofFn (fun k : Fin 91 => Energy.Graph.IntervalMatrixPositive.matrixData (coefficient k))

theorem coefficientData_read (k : Fin 91) (i j : Fin 14) :
    Energy.Graph.IntervalMatrixPositive.matrixRead 0 (coefficientData.getD k.val #[]) i j =
      coefficient k i j := by
  simp [coefficientData, Energy.Graph.IntervalMatrixPositive.matrixRead,
    Energy.Graph.IntervalMatrixPositive.matrixData]

/-- `(U² + 10⁻⁶) * 10³⁴` is exactly this integer; there is no rounding. -/
def integerThreshold : ℤ := 690890197160000000000000000000000

theorem integerThreshold_eq :
    (integerThreshold : ℚ) / 10000000000000000000000000000000000 =
      U ^ 2 + 1 / 1000000 := by
  norm_num [integerThreshold, U]

/-- Both seven-ring shared groups and the first nine six-wheel records
call this same integer-only angular gate.  The caller binds its response
array once; `CappedInteger.check` materializes the matrix once. -/
def integerCheck (nums : Fin 91 → ℕ) : Bool :=
  let basis := coefficientData
  DiskCovering.N21.Lower.Residual.CappedInteger.check (fun i j =>
    (∑ k : Fin 91, (nums k : ℤ) *
      Energy.Graph.IntervalMatrixPositive.matrixRead 0 (basis.getD k.val #[]) i j) -
        integerThreshold)

theorem integerCheck_eq (nums : Fin 91 → ℕ) :
    integerCheck nums = DiskCovering.N21.Lower.Residual.CappedInteger.check
      (fun i j => matrixNumerator nums i j - integerThreshold) := by
  simp only [integerCheck, coefficientData_read, matrixNumerator,
    DiskCovering.N21.Lower.Residual.IntegerResponse.matrixNumerator]

/-- The common integer gate returns the original weighted chord energy,
with the original Taylor intervals and `10⁻⁶` strictness margin. -/
theorem integerCheck_sound (nums : Fin 91 → ℕ) (h : integerCheck nums = true)
    (x : Fin 14 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : ∀ i, x i ≤ (DiskCovering.N21.Lower.Residual.CappedMatrix.cap : ℝ)) (hs : ∑ i, x i = 1) :
    ((U ^ 2 : ℚ) : ℝ) <
      weightedEnergy pairs (fun k => (((nums k : ℚ) / 10000000000000000 : ℚ) : ℝ))
        (DiskCovering.N21.Lower.Residual.AngleEnergy.point (angles (fun k => (nums k : ℚ) / 10000000000000000)) x) := by
  rw [integerCheck_eq] at h
  have hlower := DiskCovering.N21.Lower.Residual.CappedInteger.scaled_sound (matrixNumerator nums)
    10000000000000000000000000000000000 (U ^ 2) (1 / 1000000)
    integerThreshold (by norm_num) (by norm_num) integerThreshold_eq h x hx hc hs
  have hmatrix : (fun i j => (matrixNumerator nums i j : ℚ) /
      10000000000000000000000000000000000) =
      DiskCovering.N21.Lower.Residual.AngleEnergy.lowerMatrix (angles (fun k => (nums k : ℚ) / 10000000000000000)) := by
    calc
      _ = integerMatrix nums := by
        funext i j
        exact (DiskCovering.N21.Lower.Residual.IntegerResponse.matrix_read nums coefficient
          10000000000000000000000000000000000 i j).symm
      _ = _ := integerMatrix_eq nums
  have hquadratic : ((U ^ 2 : ℚ) : ℝ) <
      Energy.Analytic.QuadraticSimplex.average x (fun i j =>
        (DiskCovering.N21.Lower.Residual.AngleEnergy.lowerMatrix
          (angles (fun k => (nums k : ℚ) / 10000000000000000)) i j : ℝ)) := by
    rw [← hmatrix]
    exact hlower
  exact hquadratic.trans_le (DiskCovering.N21.Lower.Residual.AngleEnergy.lower_bound _
    (taylor_check _ (fun k => by positivity)) x hx hs)

end DiskCovering.N21.Lower.Residual.B14Common

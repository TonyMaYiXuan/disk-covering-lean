module

public import DiskCovering.Exact.Certificate.FiniteBucketCheck
public import DiskCovering.N21.Lower.Residual.B13WheelData

@[expose] public section

/-! Only distinct Taylor expansions and common angular lower bounds are
checked. Every original physical network is still checked against its own
rods and normalized weights, with the assigned common lower response.
The three families of checks have independent compilation blocks. -/
namespace DiskCovering.N21.Lower.Residual.B13WheelExclusion

open DiskCovering.N21.Lower.Residual.B13WheelData DiskCovering.N21.Lower.Residual.B13WheelExclusion.B13WheelData
open scoped BigOperators

def networkCheck (j : Fin 399) : Bool :=
  if h : j.val < 396 then
    DiskCovering.N21.Lower.Residual.Network.check (networkCertificate (DiskCovering.N21.Lower.Residual.B13WheelData.Bigfan.actual ⟨j.val,h⟩))
  else DiskCovering.N21.Lower.Residual.Network.check (networkCertificate (DiskCovering.N21.Lower.Residual.B13WheelData.OuterEar.actual ⟨j.val-396,by omega⟩))

def shapeCheck (r : Fin 98) : Bool :=
  DiskCovering.N21.Lower.Residual.AngleEnergy.checkShape (mkAngles r.val (fun _ => 0))

/-- Every response has denominator 10^16 and every Taylor coefficient
denominator 10^18. Accumulate integers, then cast once per matrix cell. -/
def matrixNumerator (g : Fin 191) (i j : Fin 13) : Int :=
  ∑ k : Fin 78, ((sharedResponses.getD g.val #[]).getD k.val 0 : Int) *
    termNumerator (sharedReferences.getD g.val 0).val k i j

def integerMatrix (g : Fin 191) : DiskCovering.N21.Lower.Residual.Network.Mat 13 := fun i j =>
  (matrixNumerator g i j : ℚ) / 10000000000000000000000000000000000

theorem integerMatrix_eq (g : Fin 191) :
    integerMatrix g = DiskCovering.N21.Lower.Residual.AngleEnergy.lowerMatrix (sharedAngles g) := by
  funext i j
  simp only [integerMatrix, matrixNumerator, Int.cast_sum, Int.cast_mul,
    Int.cast_natCast, DiskCovering.N21.Lower.Residual.AngleEnergy.lowerMatrix, sharedAngles, mkAngles,
    sharedResponse, term, termNumerator]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  ring

private def matrixAtLeast {n : ℕ} (lower : Int) (matrix : Fin n → Fin n → Int) : Bool :=
  decide (∀ i j, lower ≤ matrix i j)

private theorem matrixAtLeast_sound {n : ℕ} (lower : Int)
    (matrix : Fin n → Fin n → Int) (checked : matrixAtLeast lower matrix = true) :
    ∀ i j, lower ≤ matrix i j :=
  of_decide_eq_true checked

private theorem angleCoefficients_of_bounded {n a e : ℕ} (d : DiskCovering.N21.Lower.Residual.AngleEnergy.Data n a e)
    (marginPositive : 0 < d.margin) (weightsNonnegative : ∀ k, 0 ≤ d.weights k)
    (matrixBound : ∀ i j, d.target + d.margin ≤ DiskCovering.N21.Lower.Residual.AngleEnergy.lowerMatrix d i j) :
    DiskCovering.N21.Lower.Residual.AngleEnergy.checkCoefficients d = true := by
  simp only [DiskCovering.N21.Lower.Residual.AngleEnergy.checkCoefficients,
    Energy.Graph.IntervalMatrixPositive.matrixRead_matrixData, decide_eq_true_eq]
  exact ⟨marginPositive, weightsNonnegative, matrixBound⟩

/-- The original JSON threshold is 10^-5.  It is retained here, including
after several distinct physical sources share a chordwise lower response. -/
@[no_expose] def coefficientsCheck (g : Fin 191) : Bool :=
  matrixAtLeast 690980197160000000000000000000000 (matrixNumerator g)

theorem coefficientsCheck_sound (g : Fin 191) (h : coefficientsCheck g = true) :
    DiskCovering.N21.Lower.Residual.AngleEnergy.checkCoefficients (sharedAngles g) = true := by
  have hnum := matrixAtLeast_sound 690980197160000000000000000000000 (matrixNumerator g) h
  refine angleCoefficients_of_bounded (sharedAngles g) (by change (0 : ℚ) < 1 / 100000; norm_num) ?_ ?_
  · intro k
    change (0 : ℚ) ≤
      ((sharedResponses.getD g.val #[]).getD k.val 0 : ℚ) / 10000000000000000
    positivity
  · intro i j
    rw [← integerMatrix_eq]
    have hq : (690980197160000000000000000000000 : ℚ) ≤
        (matrixNumerator g i j : ℚ) := by exact_mod_cast hnum i j
    have ht : (sharedAngles g).target + (sharedAngles g).margin =
        (690980197160000000000000000000000 : ℚ) /
          10000000000000000000000000000000000 := by
      norm_num [sharedAngles, mkAngles, U]
    rw [ht]
    exact div_le_div_of_nonneg_right hq (by norm_num)

def networkBucket (j : Fin 399) : Fin 20 := ⟨j.val/20,by omega⟩
def shapeBucket (r : Fin 98) : Fin 13 := ⟨r.val/8,by omega⟩
def coefficientsBucket (g : Fin 191) : Fin 10 := ⟨g.val/20,by omega⟩

def networkBlock : Fin 20 → Bool :=
  Exact.Certificate.FiniteBucketCheck.check (List.finRange 399) networkBucket networkCheck

def shapeBlock : Fin 13 → Bool :=
  Exact.Certificate.FiniteBucketCheck.check (List.finRange 98) shapeBucket shapeCheck

def coefficientsBlock : Fin 10 → Bool :=
  Exact.Certificate.FiniteBucketCheck.check (List.finRange 191) coefficientsBucket coefficientsCheck

end DiskCovering.N21.Lower.Residual.B13WheelExclusion

module

public import DiskCovering.N16.Lower.Candidate.QuinticTableEnvelope
meta import DiskCovering.N16.Lower.Candidate.QuinticTableEnvelope
public import DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast
meta import DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast
public import DiskCovering.N16.Lower.Candidate.QuinticSemantics
meta import DiskCovering.N16.Lower.Candidate.QuinticSemantics

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N16.Lower.Candidate.QuinticRemainder

open DiskCovering.N16.Root

open Exact.Matrix.FiniteMatrixCertificate
open DiskCovering.N16.Lower.Candidate.QuinticData
open DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast
open DiskCovering.N16.Lower.Candidate.QuinticSemantics
open DiskCovering.N16.Lower.Candidate.QuinticTableSemantics

def remainderCheck : Bool :=
  allFin (fun m : Fin 2278 =>
    decide (
      |fastCoefficient m| *
          ((surplusUpper * (modes m).radius.val / 2)^6) / 720 ≤
        modeRemainder m))

theorem remainderCheck_true : remainderCheck = true := by
  native_decide

theorem remainder_bound (m : Fin 2278) :
    |fastCoefficient m| *
        ((surplusUpper * (modes m).radius.val / 2)^6) / 720 ≤
      modeRemainder m := by
  have hcheck := remainderCheck_true
  change allFin (fun m : Fin 2278 =>
    decide (
      |fastCoefficient m| *
          ((surplusUpper * (modes m).radius.val / 2)^6) / 720 ≤
        modeRemainder m)) = true at hcheck
  have hcheck' : allFin (fun m : Fin 2278 =>
      |fastCoefficient m| *
          ((surplusUpper * (modes m).radius.val / 2)^6) / 720 ≤
        modeRemainder m) = true := by
    simpa only [decide_eq_true_eq] using hcheck
  exact (allFin_eq_true_iff (P := fun m : Fin 2278 =>
    |fastCoefficient m| *
        ((surplusUpper * (modes m).radius.val / 2)^6) / 720 ≤
      modeRemainder m)).mp hcheck' m

end DiskCovering.N16.Lower.Candidate.QuinticRemainder

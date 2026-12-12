module

public import DiskCovering.N11.Lower.Candidate.SixthData
meta import DiskCovering.N11.Lower.Candidate.SixthData

@[expose] public section

namespace DiskCovering.N11.Lower.Candidate.ProofTasks

set_option maxHeartbeats 0
set_option maxRecDepth 32768

private def phaseAt11 (cert : DiskCovering.N11.Lower.Candidate.CandidateSixthSchema11.Certificate)
    (m : DiskCovering.N11.Lower.Candidate.CandidateSixthSchema11.Mode) : Prop :=
  (∑ i : Fin 9, DiskCovering.N11.Lower.Candidate.CandidateSixthSchema11.frequency cert m i) = 0 ∧
  DiskCovering.N11.Lower.Candidate.CandidateSixthSchema11.residue cert m =
    cert.radianArgument.get (cert.trigRef.get m) ∧
  0 ≤ (DiskCovering.N11.Lower.Candidate.CandidateSixthSchema11.radiusBounds cert m).lo ∧
  ∀ i : Fin 9,
    |DiskCovering.N11.Lower.Candidate.CandidateSixthSchema11.code cert m i| ≤ 1 ∧
      ((cert.radiusClass.get m).val : ℚ) * DiskCovering.N11.Lower.Candidate.CandidateSixthSchema11.code cert m i =
        (DiskCovering.N11.Lower.Candidate.CandidateSixthSchema11.centerTwice cert m : ℚ) -
          2 * (DiskCovering.N11.Lower.Candidate.CandidateSixthSchema11.tail cert m i : ℚ)

private theorem actualPhase11_all :
    ∀ m : DiskCovering.N11.Lower.Candidate.CandidateSixthSchema11.Mode, phaseAt11 DiskCovering.N11.Lower.Candidate.CandidateSixthData11.actual m := by
  unfold phaseAt11
  native_decide

theorem actualPhase11_check :
    DiskCovering.N11.Lower.Candidate.CandidateSixthSchema11.checkPhase DiskCovering.N11.Lower.Candidate.CandidateSixthData11.actual = true := by
  unfold DiskCovering.N11.Lower.Candidate.CandidateSixthSchema11.checkPhase
  rw [decide_eq_true_eq]
  simpa [phaseAt11] using actualPhase11_all


end DiskCovering.N11.Lower.Candidate.ProofTasks

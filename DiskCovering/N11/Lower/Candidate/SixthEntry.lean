module

public import DiskCovering.N11.Lower.Candidate.SixthSound
meta import DiskCovering.N11.Lower.Candidate.SixthSound
public import DiskCovering.N11.Lower.Candidate.SixthData
meta import DiskCovering.N11.Lower.Candidate.SixthData
public import DiskCovering.N11.Lower.Candidate.Extension
meta import DiskCovering.N11.Lower.Candidate.Extension

@[expose] public section

/-!
The single candidate work item's public integration endpoint.

This is a conditional adapter. The two fixed finite acceptance goals are
proved in the actual-gate modules, and the same-root input is supplied by
the root work item. External reports do not discharge these Lean goals.
Finite evaluation follows the current the verification policy policy, including
authenticated native_decide where appropriate.

Fixed goals (write their actual proofs in a separate acceptance module):

  CandidateSixthSchema11.checkSixth11 CandidateSixthData11.actual = true
  CandidateResponse11.checkResponse11 CandidateResponse11.actual = true

The adapter consumes both original Boolean goals; their implementation and
splitting are independent of this mathematical statement.
-/

namespace DiskCovering.N11.CandidateSixthEntry11

open Candidate CandidateBridgeContracts11
noncomputable section

/-- This is the original CandidateLowerGoal consumed by the compressed
classification/residual/upper target. The supplied root must still be the
same root used for all weights, anchors, contacts and KKT balances. -/
theorem candidate_lower_of_fixed_checks
    (w : Edge → ℝ) (θstar : Angle) (zstar : Node → Point)
    (hroot : RootHypotheses w θstar zstar)
    (hresponse : CandidateResponse11.checkResponse11 CandidateResponse11.actual = true)
    (hfinite : CandidateSixthSchema11.checkSixth11 CandidateSixthData11.actual = true) :
    CandidateLowerGoal := by
  exact CandidateExtension11.candidate_lower_of_parts w θstar zstar hroot hresponse
    (CandidateSixthSound11.checkSixth11_sound CandidateSixthData11.actual hfinite)


end
end DiskCovering.N11.CandidateSixthEntry11

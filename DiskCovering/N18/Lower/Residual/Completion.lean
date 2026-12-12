module

import Mathlib.Data.List.FinRange
public import DiskCovering.N18.Lower.Residual.DataTransport
public import DiskCovering.N18.Lower.Classification.DataCensus
meta import DiskCovering.N18.Lower.Residual.DataTransport
meta import DiskCovering.N18.Lower.Classification.DataCensus

@[expose] public section

namespace DiskCovering.N18.Lower.Residual.Forest
open Root (thresholdU)

abbrev noncandidateCase := Data.noncandidateCase

private def noncandidateCensusRowCheck (i : Fin 5058) : Bool :=
  decide ((noncandidateCase i).anchors + 1 = (Classification.Census.graphAt i.val).B) &&
  decide ((noncandidateCase i).graph.faces = (Classification.Census.graphAt i.val).faces)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem noncandidateCensusCheck :
    (List.finRange 5058).all noncandidateCensusRowCheck = true := by native_decide

/-- Bind the entire physical face tables, in their original order, to the
independent 15-kernel census. -/
theorem noncandidate_census_binding (i : Fin 5058) :
    (noncandidateCase i).anchors + 1 =
      (Classification.Census.graphAt i.val).B ∧
    (noncandidateCase i).graph.faces =
      (Classification.Census.graphAt i.val).faces := by
  have h := List.all_eq_true.mp noncandidateCensusCheck i (List.mem_finRange i)
  unfold noncandidateCensusRowCheck at h
  obtain ⟨hanchors, hfaces⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true hanchors, of_decide_eq_true hfaces⟩

theorem excludes (i : Fin 5058) {r : ℝ}
    (R : Realization (noncandidateCase i).graph r)
    (hr : r ≤ (thresholdU : ℝ))
    (hm : (noncandidateCase i).matrix.Contains R.theta) : False :=
  (noncandidateCase i).excludes R hr hm

end DiskCovering.N18.Lower.Residual.Forest

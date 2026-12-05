module

public import DiskCovering.N11.Lower.Classification.CensusExitTerminal92Prep

@[expose] public section

namespace DiskCovering.N11.ProofTasks

open DiskCovering
open DiskCovering.N11
open DiskCovering.N11.Classification
open DiskCovering.N11.ResidualGeometry

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem terminal92_classify11 {ρ : ℝ}
    (row : CensusState11) (θr : ResidualGeometry.Angle) (zr : ℕ → Point)
    (hrealr : ResidualGeometry.Realization (rowCaseData11 row) θr zr ρ)
    (hshape : checkShape (rowCaseData11 row) = true)
    (hclass : classifyOne row (graphAnchorDistanceMatrix row) actualCensus11.farkas92
      (actualSurvivors92 ++ [actualCandidateState]) = true) :
    ((∃ (θ : ResidualGeometry.Angle) (z : ℕ → Point),
      ResidualGeometry.Realization ResidualGeometry.candidateCase θ z ρ) ∨
    ∃ k : Fin 54, k ∈ WeakCensus11.keepSlots ∧
      ∃ (θ : ResidualGeometry.Angle) (z : ℕ → Point),
        ResidualGeometry.Realization (ResidualGeometry.actualCases k) θ z ρ) ∨
    ∃ (row' : CensusState11) (r : FarkasRow11),
      lookupFarkasByDistance actualCensus11.farkas92
        (graphAnchorDistanceMatrix row') = some r ∧
      checkFarkasForState r row' = true ∧
      checkShape (rowCaseData11 row') = true ∧
      ∃ (θ : ResidualGeometry.Angle) (z : ℕ → Point),
        ResidualGeometry.Realization (rowCaseData11 row') θ z ρ := by
  rcases classifyOne_true_unpack11 row (graphAnchorDistanceMatrix row)
      actualCensus11.farkas92 (actualSurvivors92 ++ [actualCandidateState]) hclass with
    hsurvivor | ⟨r, hlookup, hcheck⟩
  · rcases survivor92_unpack11 row hsurvivor with hactual | hcandidate
    · obtain ⟨k, hk, hstate⟩ := hactual
      have hs := faceStateEqual_true_unpack11 row
        (residualState (ResidualGeometry.actualCases k)) hstate
      have hfaces : (rowCaseData11 row).faces =
          (ResidualGeometry.actualCases k).faces := by
        simpa [rowCaseData11, residualState, actualFaces_canonical11 k] using hs.2.2
      have hrealTarget := realization_rewrite11 (c := rowCaseData11 row)
        (d := ResidualGeometry.actualCases k) hs.1 hs.2.1 hfaces hrealr
      exact Or.inl (Or.inr ⟨k, hk, θr, zr, hrealTarget⟩)
    · have hs := faceStateEqual_true_unpack11 row actualCandidateState hcandidate
      have hfaces : (rowCaseData11 row).faces = ResidualGeometry.candidateCase.faces := by
        simpa [rowCaseData11, actualCandidateState, residualState,
          candidateFaces_canonical11] using hs.2.2
      have hrealTarget := realization_rewrite11 (c := rowCaseData11 row)
        (d := ResidualGeometry.candidateCase) hs.1 hs.2.1 hfaces hrealr
      exact Or.inl (Or.inl ⟨θr, zr, hrealTarget⟩)
  · exact Or.inr ⟨row, r, hlookup, hcheck, hshape, θr, zr, hrealr⟩

end
end DiskCovering.N11.ProofTasks

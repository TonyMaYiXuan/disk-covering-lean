module

public import DiskCovering.N11.Lower.Classification.CensusExitTerminal101Prep

@[expose] public section

namespace DiskCovering.N11.ProofTasks

open DiskCovering
open DiskCovering.N11
open DiskCovering.N11.Classification
open DiskCovering.N11.ResidualGeometry

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem terminal101_classify11 {ρ : ℝ}
    (row : CensusState11) (θr : ResidualGeometry.Angle) (zr : ℕ → Point)
    (hrealr : ResidualGeometry.Realization (rowCaseData11 row) θr zr ρ)
    (hshape : checkShape (rowCaseData11 row) = true)
    (hclass : classifyOne row (graphAnchorDistanceMatrix row) actualCensus11.farkas101
      actualSurvivors101 = true) :
    (∃ k : Fin 54, k ∈ WeakCensus11.keepSlots ∧
      ∃ (θ : ResidualGeometry.Angle) (z : ℕ → Point),
        ResidualGeometry.Realization (ResidualGeometry.actualCases k) θ z ρ) ∨
    ∃ (row' : CensusState11) (r : FarkasRow11),
      lookupFarkasByDistance actualCensus11.farkas101
        (graphAnchorDistanceMatrix row') = some r ∧
      checkFarkasForState r row' = true ∧
      checkShape (rowCaseData11 row') = true ∧
      ∃ (θ : ResidualGeometry.Angle) (z : ℕ → Point),
        ResidualGeometry.Realization (rowCaseData11 row') θ z ρ := by
  rcases classifyOne_true_unpack11 row (graphAnchorDistanceMatrix row)
      actualCensus11.farkas101 actualSurvivors101 hclass with
    hsurvivor | ⟨r, hlookup, hcheck⟩
  · obtain ⟨k, hk, hstate⟩ := survivor101_unpack11 row hsurvivor
    have hs := faceStateEqual_true_unpack11 row
      (residualState (ResidualGeometry.actualCases k)) hstate
    have hfaces : (rowCaseData11 row).faces =
        (ResidualGeometry.actualCases k).faces := by
      simpa [rowCaseData11, residualState, actualFaces_canonical11 k] using hs.2.2
    have hrealTarget := realization_rewrite11 (c := rowCaseData11 row)
      (d := ResidualGeometry.actualCases k) hs.1 hs.2.1 hfaces hrealr
    exact Or.inl ⟨k, hk, θr, zr, hrealTarget⟩
  · exact Or.inr ⟨row, r, hlookup, hcheck, hshape, θr, zr, hrealr⟩

end
end DiskCovering.N11.ProofTasks

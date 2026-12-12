module

public import DiskCovering.N11.Lower.Classification.CensusExitDecode
public import DiskCovering.N11.Lower.Classification.CensusTerminal
public import DiskCovering.N11.Lower.Classification.CensusExitFarkas

@[expose] public section

-- Folded from CensusExitTerminal92Prep.lean
namespace DiskCovering.N11.Lower.Classification.ProofTasks

open DiskCovering
open Root
open DiskCovering.N11.Lower.Classification.CensusData CensusData.Rows92 CensusData.Rows101 CensusData.FarkasRows92 CensusData.FarkasRows101
open DiskCovering.N11.Lower.Classification.Frontier11 Frontier.Frontier11
open Residual.ResidualGeometry

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem terminal92_prepare11 {ρ : ℝ}
    (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ)
    (fuel : ℕ) (s : MaskState)
    (hc : Compatible11 input fuel s)
    (hfamily : input.data.boundaryCount = 9 ∧ input.data.interiorCount = 2)
    (hsupport : selectedSupport11 input s)
    (hfrontier : s.frontier = 0)
    (hvertices : s.vertices = 2 ^ 11 - 1)
    (haccept : acceptMask 9 2 actualCensus11.rows92 decodedBuckets92 s.selected = true)
    :
    ∃ (i : ℕ) (row : CensusState11) (θ : Residual.ResidualGeometry.Angle) (z : ℕ → Point),
      actualCensus11.rows92[i]? = some row ∧
      Residual.ResidualGeometry.Realization (rowCaseData11 row) θ z ρ := by
  obtain ⟨i, row, shift, reflect, swap, hrow, hfaces, hB, hI,
      hshape, hshift, htransport⟩ := terminalDecode11 input fuel s hc hfamily
      (Or.inl rfl) hsupport hfrontier hvertices actualCensus11.rows92
      decodedBuckets92 haccept
      (fun i row hrow => row92TransportCheck11_of_get i row hrow)
  obtain ⟨θr, zr, hrealr⟩ := rowRealizationFromCode11 input row shift reflect swap
    hB hI hfaces hshape hshift htransport
  exact ⟨i, row, θr, zr, hrow, hrealr⟩

end
end DiskCovering.N11.Lower.Classification.ProofTasks
-- Folded from CensusExitTerminal92Classify.lean
namespace DiskCovering.N11.Lower.Classification.ProofTasks

open DiskCovering
open Root
open DiskCovering.N11.Lower.Classification.CensusData CensusData.Rows92 CensusData.Rows101 CensusData.FarkasRows92 CensusData.FarkasRows101
open Residual.ResidualGeometry

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem terminal92_classify11 {ρ : ℝ}
    (row : CensusState11) (θr : Residual.ResidualGeometry.Angle) (zr : ℕ → Point)
    (hrealr : Residual.ResidualGeometry.Realization (rowCaseData11 row) θr zr ρ)
    (hshape : checkShape (rowCaseData11 row) = true)
    (hclass : classifyOne row (graphAnchorDistanceMatrix row) actualCensus11.farkas92
      (actualSurvivors92 ++ [actualCandidateState]) = true) :
    ((∃ (θ : Residual.ResidualGeometry.Angle) (z : ℕ → Point),
      Residual.ResidualGeometry.Realization Residual.ResidualGeometry.candidateCase θ z ρ) ∨
    ∃ k : Fin 54, k ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.keepSlots ∧
      ∃ (θ : Residual.ResidualGeometry.Angle) (z : ℕ → Point),
        Residual.ResidualGeometry.Realization (Residual.ResidualGeometry.actualCases k) θ z ρ) ∨
    ∃ (row' : CensusState11) (r : FarkasRow11),
      lookupFarkasByDistance actualCensus11.farkas92
        (graphAnchorDistanceMatrix row') = some r ∧
      checkFarkasForState r row' = true ∧
      checkShape (rowCaseData11 row') = true ∧
      ∃ (θ : Residual.ResidualGeometry.Angle) (z : ℕ → Point),
        Residual.ResidualGeometry.Realization (rowCaseData11 row') θ z ρ := by
  rcases classifyOne_true_unpack11 row (graphAnchorDistanceMatrix row)
      actualCensus11.farkas92 (actualSurvivors92 ++ [actualCandidateState]) hclass with
    hsurvivor | ⟨r, hlookup, hcheck⟩
  · rcases survivor92_unpack11 row hsurvivor with hactual | hcandidate
    · obtain ⟨k, hk, hstate⟩ := hactual
      have hs := faceStateEqual_true_unpack11 row
        (residualState (Residual.ResidualGeometry.actualCases k)) hstate
      have hfaces : (rowCaseData11 row).faces =
          (Residual.ResidualGeometry.actualCases k).faces := by
        simpa [rowCaseData11, residualState, actualFaces_canonical11 k] using hs.2.2
      have hrealTarget := realization_rewrite11 (c := rowCaseData11 row)
        (d := Residual.ResidualGeometry.actualCases k) hs.1 hs.2.1 hfaces hrealr
      exact Or.inl (Or.inr ⟨k, hk, θr, zr, hrealTarget⟩)
    · have hs := faceStateEqual_true_unpack11 row actualCandidateState hcandidate
      have hfaces : (rowCaseData11 row).faces = Residual.ResidualGeometry.candidateCase.faces := by
        simpa [rowCaseData11, actualCandidateState, residualState,
          candidateFaces_canonical11] using hs.2.2
      have hrealTarget := realization_rewrite11 (c := rowCaseData11 row)
        (d := Residual.ResidualGeometry.candidateCase) hs.1 hs.2.1 hfaces hrealr
      exact Or.inl (Or.inl ⟨θr, zr, hrealTarget⟩)
  · exact Or.inr ⟨row, r, hlookup, hcheck, hshape, θr, zr, hrealr⟩

end
end DiskCovering.N11.Lower.Classification.ProofTasks
-- Folded from CensusExitDispositionBridge92.lean
namespace DiskCovering.N11.Lower.Classification.ProofTasks

open DiskCovering.N11.Lower.Classification.CensusData CensusData.Rows92 CensusData.Rows101 CensusData.FarkasRows92 CensusData.FarkasRows101

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem disposition92_at11
    (hdisp : classifyRows actualCensus11.rows92
      (actualCensus11.rows92.map graphAnchorDistanceMatrix)
      actualCensus11.farkas92 (actualSurvivors92 ++ [actualCandidateState]) = true)
    (i : ℕ) (row : CensusState11)
    (hrow : actualCensus11.rows92[i]? = some row) :
    classifyOne row (graphAnchorDistanceMatrix row) actualCensus11.farkas92
      (actualSurvivors92 ++ [actualCandidateState]) = true := by
  have hkey : (actualCensus11.rows92.map graphAnchorDistanceMatrix)[i]? =
      some (graphAnchorDistanceMatrix row) := by simp [hrow]
  exact classifyRows_true_at11 actualCensus11.rows92
    (actualCensus11.rows92.map graphAnchorDistanceMatrix) actualCensus11.farkas92
    (actualSurvivors92 ++ [actualCandidateState]) hdisp i row
    (graphAnchorDistanceMatrix row) (by simpa using hrow) hkey

end DiskCovering.N11.Lower.Classification.ProofTasks

namespace DiskCovering.N11.Lower.Classification.ProofTasks
open Root (radius_in_interval)

open DiskCovering.N11.Lower.Classification.CensusData CensusData.Rows92 CensusData.Rows101 CensusData.FarkasRows92 CensusData.FarkasRows101
open DiskCovering.N11.Lower.Classification.Frontier11 Frontier.Frontier11
open Residual.ResidualGeometry
open Residual.ResidualSemantics11

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem censusGoal92_of_fixed_checks {ρ : ℝ}
    (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ)
    (hfamily : input.data.boundaryCount = 9 ∧ input.data.interiorCount = 2)
    (hsearch : Frontier.Frontier11.searchFuel
      (Frontier.Frontier11.acceptMask 9 2 actualCensus11.rows92 decodedBuckets92)
      11 (Frontier.Frontier11.initialState input.data.boundaryCount) = true)
    (hdisp : classifyRows actualCensus11.rows92
      (actualCensus11.rows92.map graphAnchorDistanceMatrix)
      actualCensus11.farkas92 (actualSurvivors92 ++ [actualCandidateState]) = true) :
    (∃ (θ : Residual.ResidualGeometry.Angle) (z : ℕ → Point),
      Residual.ResidualGeometry.Realization Residual.ResidualGeometry.candidateCase θ z ρ) ∨
    ∃ k : Fin 54, k ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.keepSlots ∧
      ∃ (θ : Residual.ResidualGeometry.Angle) (z : ℕ → Point),
        Residual.ResidualGeometry.Realization (Residual.ResidualGeometry.actualCases k) θ z ρ := by
  exact searchFuel_support11 input
    (Frontier.Frontier11.acceptMask 9 2 actualCensus11.rows92 decodedBuckets92)
    11
    (fun fuel s hc hs hf hv ha => by
      obtain ⟨i, row, θr, zr, hrow, hrealr⟩ :=
        terminal92_prepare11 input fuel s hc hfamily hs hf hv ha
      have hclass := disposition92_at11 hdisp i row hrow
      rcases terminal92_classify11 row θr zr hrealr
        (row92_caseShape_of_get11 row i hrow) hclass with hgood | hbad
      · exact hgood
      · rcases hbad with ⟨row', r, hlookup, hcheck, hshape, θ, z, hreal⟩
        exact (eliminateFarkas92 row' r hlookup hcheck hshape hreal
          (lt_of_lt_of_le input.radius_slack radius_in_interval.2).le).elim)
    hsearch (by simp [hfamily.1])

end DiskCovering.N11.Lower.Classification.ProofTasks

module

public import DiskCovering.N11.Lower.Classification.CensusExitTerminal92Classify
public import DiskCovering.N11.Lower.Classification.CensusExitDispositionBridge92
public import DiskCovering.N11.Lower.Classification.CensusExitFarkas

@[expose] public section

namespace DiskCovering.N11.ProofTasks

open DiskCovering.N11.Classification
open DiskCovering.N11.Frontier11
open DiskCovering.N11.ResidualGeometry
open DiskCovering.N11.ResidualSemantics11

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem censusGoal92_of_fixed_checks {ρ : ℝ}
    (input : WeakCensus11.WeakCensusRodInput11 ρ)
    (hfamily : input.data.boundaryCount = 9 ∧ input.data.interiorCount = 2)
    (hsearch : Frontier11.searchFuel
      (Frontier11.acceptMask 9 2 actualCensus11.rows92 decodedBuckets92)
      11 (Frontier11.initialState input.data.boundaryCount) = true)
    (hdisp : classifyRows actualCensus11.rows92
      (actualCensus11.rows92.map graphAnchorDistanceMatrix)
      actualCensus11.farkas92 (actualSurvivors92 ++ [actualCandidateState]) = true) :
    (∃ (θ : ResidualGeometry.Angle) (z : ℕ → Point),
      ResidualGeometry.Realization ResidualGeometry.candidateCase θ z ρ) ∨
    ∃ k : Fin 54, k ∈ WeakCensus11.keepSlots ∧
      ∃ (θ : ResidualGeometry.Angle) (z : ℕ → Point),
        ResidualGeometry.Realization (ResidualGeometry.actualCases k) θ z ρ := by
  exact searchFuel_support11 input
    (Frontier11.acceptMask 9 2 actualCensus11.rows92 decodedBuckets92)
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

end DiskCovering.N11.ProofTasks

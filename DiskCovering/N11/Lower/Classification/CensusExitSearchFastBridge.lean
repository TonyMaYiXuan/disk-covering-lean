module

public import DiskCovering.N11.Lower.Classification.CensusExitFrontierAcceptFast92
public import DiskCovering.N11.Lower.Classification.CensusExitBridge
public import DiskCovering.N11.Lower.Classification.CensusExitFrontierRuntime

@[expose] public section

-- Folded from CensusExitAcceptFast92.lean
namespace DiskCovering.N11.Lower.Classification.ProofTasks

open DiskCovering.N11.Lower.Classification.CensusData CensusData.Rows92 CensusData.Rows101 CensusData.FarkasRows92 CensusData.FarkasRows101
open DiskCovering.N11.Lower.Classification.Frontier11 Frontier.Frontier11

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem acceptMaskFast92_sound (selected : Nat)
    (hfast : acceptMaskFast92 selected = true) :
    acceptMask 9 2 actualCensus11.rows92 decodedBuckets92 selected = true := by
  simpa [decodedBuckets92Fast, decodedBuckets92] using
    (acceptMaskFast92_sound_pure selected hfast)

end DiskCovering.N11.Lower.Classification.ProofTasks

namespace DiskCovering.N11.Lower.Classification.ProofTasks

open DiskCovering.N11.Lower.Classification.Frontier11 Frontier.Frontier11
open DiskCovering.N11.Lower.Classification.CensusData CensusData.Rows92 CensusData.Rows101 CensusData.FarkasRows92 CensusData.FarkasRows101

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem searchFuel_mono {accept₁ accept₂ : Nat → Bool}
    (haccept : ∀ selected, accept₁ selected = true →
      accept₂ selected = true) :
    ∀ fuel s, searchFuel accept₁ fuel s = true →
      searchFuel accept₂ fuel s = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro s hcheck
      by_cases hterminal : s.frontier = 0 ∧ s.vertices = 2 ^ 11 - 1
      · simpa [searchFuel, hterminal.1, hterminal.2] using
          haccept s.selected (by simpa [searchFuel, hterminal.1, hterminal.2]
            using hcheck)
      · by_cases hfrontier : s.frontier = 0
        · by_cases hvertices : s.vertices = 2 ^ 11 - 1
          · exact (hterminal ⟨hfrontier, hvertices⟩).elim
          · have hvertices' : ¬ s.vertices = 2047 := by
              simpa using hvertices
            simp [searchFuel, hfrontier, hvertices']
        · simp [searchFuel, hfrontier]
  | succ fuel ih =>
      intro s hcheck
      by_cases hcut :
          popCount s.frontier 55 > 3 * (fuel + 1) ∨
            11 - popCount s.vertices 11 > 3 * (fuel + 1)
      · simp [searchFuel, hcut]
      · by_cases hfrontier : s.frontier = 0
        · by_cases hvertices : s.vertices = 2 ^ 11 - 1
          · have hcut₁ : ¬ 3 * (fuel + 1) < popCount s.frontier 55 := by
              intro h
              exact hcut (Or.inl h)
            have hcut₂ : ¬ 3 * (fuel + 1) <
                11 - popCount s.vertices 11 := by
              intro h
              exact hcut (Or.inr h)
            have hcut₁' : ¬ 3 * (fuel + 1) < popCount 0 55 := by
              simpa [hfrontier] using hcut₁
            have hcut₂' : ¬ 3 * (fuel + 1) <
                11 - popCount 2047 11 := by
              simpa [hvertices] using hcut₂
            have ha : accept₁ s.selected = true := by
              simpa [searchFuel, hcut₁', hcut₂', hfrontier, hvertices]
                using hcheck
            simpa [searchFuel, hcut₁', hcut₂', hfrontier, hvertices]
              using haccept s.selected ha
          · have hcut₁ : ¬ 3 * (fuel + 1) < popCount s.frontier 55 := by
              intro h
              exact hcut (Or.inl h)
            have hcut₂ : ¬ 3 * (fuel + 1) <
                11 - popCount s.vertices 11 := by
              intro h
              exact hcut (Or.inr h)
            have hcut₁' : ¬ 3 * (fuel + 1) < popCount 0 55 := by
              simpa [hfrontier] using hcut₁
            have hvertices' : ¬ s.vertices = 2047 := by
              simpa using hvertices
            simp [searchFuel, hcut₁', hcut₂, hfrontier, hvertices']
        · have hall :
              (bitIndices (candidates s) 165).all
                (fun f => searchFuel accept₁ fuel (advance s f)) = true := by
            have hcut₁ : ¬ 3 * (fuel + 1) < popCount s.frontier 55 := by
              intro h
              exact hcut (Or.inl h)
            have hcut₂ : ¬ 3 * (fuel + 1) <
                11 - popCount s.vertices 11 := by
              intro h
              exact hcut (Or.inr h)
            simpa [searchFuel, hcut₁, hcut₂, hfrontier] using hcheck
          have hall₂ :
              (bitIndices (candidates s) 165).all
                (fun f => searchFuel accept₂ fuel (advance s f)) = true := by
            apply List.all_eq_true.mpr
            intro f hf
            exact ih (advance s f) (List.all_eq_true.mp hall f hf)
          have hcut₁ : ¬ 3 * (fuel + 1) < popCount s.frontier 55 := by
            intro h
            exact hcut (Or.inl h)
          have hcut₂ : ¬ 3 * (fuel + 1) <
              11 - popCount s.vertices 11 := by
            intro h
            exact hcut (Or.inr h)
          simpa [searchFuel, hcut₁, hcut₂, hfrontier] using hall₂

theorem search92_original_of_fast
    (hfast : searchFuelFast acceptMaskFast92 11 (initialState 9) = true) :
    searchFuel (acceptMask 9 2 actualCensus11.rows92 decodedBuckets92)
      11 (initialState 9) = true := by
  have hfast' : searchFuel acceptMaskFast92 11 (initialState 9) = true := by
    simpa [searchFuelFast_eq] using hfast
  exact searchFuel_mono
    (accept₁ := acceptMaskFast92)
    (accept₂ := acceptMask 9 2 actualCensus11.rows92 decodedBuckets92)
    acceptMaskFast92_sound 11 (initialState 9) hfast'

end DiskCovering.N11.Lower.Classification.ProofTasks

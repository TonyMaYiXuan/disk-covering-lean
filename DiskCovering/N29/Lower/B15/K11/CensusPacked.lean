module

public import DiskCovering.N29.Lower.B15.K11.CensusPackedRuntime
meta import DiskCovering.N29.Lower.B15.K11.CensusPackedRuntime
import DiskCovering.N29.Lower.B15.K11.CensusPackedBranchProof

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus

open DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Packed
open DiskCovering.N29.Lower.Classification.CensusBits

set_option maxHeartbeats 30000
set_option maxRecDepth 4096

attribute [local irreducible] pool two checkPacked search seen spent branchDense branchingFast

private theorem checkPacked_eq (s : Complex) (n : ℕ) :
    (prunePacked (vertexCounts s) (rimMissing s) (selected s) n ||
      checkPacked ⟨fun _ => s⟩ s.card (Catalog.skeleton s).card (rimMissing s) (seen s) (spent s)
        (vertexCounts s) (incidenceDepth edgesFor (seen s)) (selected s) (blockedMask (spent s)) n) =
      search s n := by
  induction n generalizing s with
  | zero =>
    by_cases within : withinDegreeReach (vertexCounts s) 0
    · simp only [prunePacked, checkPacked, within, decide_true, Bool.not_true, Bool.false_or, quickLeaf_eq, search]
    · simp only [prunePacked, checkPacked, within, decide_false, Bool.not_false, Bool.true_or,
        search_of_unreachable_degree s 0 within]
  | succ n ih =>
    by_cases within : withinDegreeReach (vertexCounts s) (n+1) ∧
      withinBudget (vertexCounts s) (rimMissing s) (selected s) (n+1)
    · rw [prunePacked, checkPacked, search, decide_eq_true within, Bool.not_true, Bool.false_or]
      dsimp only
      rw [forceEntries_eq, branchDense_eq _ _ _ _ (forcedFresh s (seen s)), branchingFast_closed,
        forcedMasks_eq, List.length_map, forcedCount, List.all_map]
      unfold fits
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      constructor <;> intro checked f hf <;> specialize checked f hf <;>
        have entry := branch_entry s hf <;>
        have size := (Finset.card_insert_of_notMem entry.2).symm <;>
        simpa only [Function.comp_apply, encoded, Thunk.get, size,
          advanceSkeletonCount s f entry.1, advanceRimMissing s f entry.1,
          vertexCounts_insert s f entry.2, pushNewDepth_eq, selected_insert s entry.1, addBlocked_eq,
          advance_seen, advance_spent s f entry.2, ih] using checked
    · have discharged : search s (n+1) = true := by
        by_cases degrees : withinDegreeReach (vertexCounts s) (n+1)
        · exact search_of_budget_shortfall s (n+1) (fun h => within ⟨degrees,h⟩)
        · exact search_of_unreachable_degree s (n+1) degrees
      rw [prunePacked, decide_eq_false within, Bool.not_false, Bool.true_or, discharged]

@[no_expose] def packedSearch (s : Complex) (n : ℕ) : Bool :=
  let degree := vertexCounts s
  let missing := rimMissing s
  let picked := selected s
  prunePacked degree missing picked n ||
    checkPacked ⟨fun _ => s⟩ s.card (Catalog.skeleton s).card missing (seen s) (spent s) degree
      (incidenceDepth edgesFor (seen s)) picked (blockedMask (spent s)) n

@[csimp] theorem search_eq_packed : search = packedSearch := by
  funext s n
  exact (checkPacked_eq s n).symm

end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus

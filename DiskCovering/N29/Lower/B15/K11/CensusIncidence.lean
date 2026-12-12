module

public import DiskCovering.N29.Lower.B15.K11.CensusIncidenceBook
meta import DiskCovering.N29.Lower.B15.K11.CensusIncidenceBook

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Packed

open DiskCovering.N29.Lower.Classification.CensusBits
open Exact.Certificate.FiniteBitset

set_option maxRecDepth 4096
set_option maxHeartbeats 60000

attribute [local irreducible] encodedAt edgesFor poolShapes selected incidenceDepth
  forcedMasks isForced
private theorem full_iff (i : FaceIndex) (seen : Nat) :
    3 ≤ visitedCount (edgesFor i) seen ↔ (encodedAt i).2 &&& seen = (encodedAt i).2 := by
  unfold visitedCount
  constructor
  · intro full
    have lower : (edgesFor i).card ≤ ((edgesFor i).filter (fun e => seen.testBit e.val = true)).card := by
      rw [edgesFor_card]
      exact full
    have same : (edgesFor i).filter (fun e => seen.testBit e.val = true) = edgesFor i :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) lower
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    cases hit : (encodedAt i).2.testBit j
    · rfl
    · have below : j < 69 := by
        by_contra! beyond
        rw [shapeAt, shape_tail _ _ beyond] at hit
        contradiction
      have inShape : (⟨j,below⟩ : EdgeIndex) ∈ edgesFor i := by
        unfold edgesFor
        exact mem_members.mpr hit
      have inBoth : (⟨j,below⟩ : EdgeIndex) ∈ (edgesFor i).filter (fun e => seen.testBit e.val = true) := by
        rw [same]
        exact inShape
      have active := (Finset.mem_filter.mp inBoth).2
      simp only [active, Bool.true_and]
  · intro full
    have same : (edgesFor i).filter (fun e => seen.testBit e.val = true) = edgesFor i := by
      apply Finset.filter_true_of_mem
      intro e hit
      have shapeMem : e ∈ members 69 (encodedAt i).2 := by
        simpa only [edgesFor] using hit
      have belongs : (encodedAt i).2.testBit e.val = true := mem_members.mp shapeMem
      have bit := congrArg (fun x : Nat => x.testBit e.val) full
      simpa only [Nat.testBit_and, belongs, Bool.true_and] using bit
    rw [same, edgesFor_card]

def forceEntries (depth : IncidenceDepth) (picked : Nat) : List FaceMask :=
  (addressesFin 166 (depth.three ^^^ (depth.three &&& picked))).map encodedAt

theorem forceEntries_eq (s : Complex) (seen : Nat) :
    forceEntries (incidenceDepth edgesFor seen) (selected s) = forcedMasks s seen := by
  have order : poolShapes.filter (isForced s seen) =
      ((List.finRange 166).filter (fun i => isForced s seen (encodedAt i))).map encodedAt := by
    rw [←poolShapeOrder, List.filter_map]
    rfl
  unfold forceEntries forcedMasks
  rw [addressesFin_eq, order]
  apply congrArg (List.map encodedAt)
  apply List.filter_congr
  intro i _
  have cover : decide (3 ≤ visitedCount (edgesFor i) seen) =
      decide ((encodedAt i).2 &&& seen = (encodedAt i).2) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using full_iff i seen
  simp only [Nat.testBit_xor, Nat.testBit_and, incidenceDepth, depthMask, selected, bit_pack_fin,
    cover, isForced, decide_not]
  generalize decide ((encodedAt i).2 &&& seen = (encodedAt i).2) = full
  generalize decide ((encodedAt i).1 ∈ s) = active
  cases full <;> cases active <;> rfl

end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Packed

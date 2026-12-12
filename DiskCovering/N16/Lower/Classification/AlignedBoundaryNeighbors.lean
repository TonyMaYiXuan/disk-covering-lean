module

public import DiskCovering.N16.Lower.Classification.AlignedSites

@[expose] public section

/-! The previous/next boundary slots are exactly the raw predecessor and
successor of the same owner in the actual cyclic boundary walk. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

noncomputable section

theorem CyclicBoundaryOwnerWalk.aligned_boundary_neighbors
    {r : ℝ} {centers : Fin 16 → Point}
    (model : CyclicBoundaryOwnerWalk 16 r centers) (e : Fin 16 ≃ Fin 16)
    (hB : model.ownerEntrySequence.length ≤ 16)
    (hfirst : ∀ i : Fin model.ownerEntrySequence.length,
      normalizedCoverCenters model (e ⟨i.val, lt_of_lt_of_le i.isLt hB⟩) = model.anchorOwner i)
    (i : Fin model.ownerEntrySequence.length) :
    let B := model.ownerEntrySequence.length
    let previous : Fin 16 := ⟨(i.val+B-1)%B,
      lt_of_lt_of_le (Nat.mod_lt _ (by have := model.ownerEntrySequence_length_ge_eleven; omega)) hB⟩
    let following : Fin 16 := ⟨(i.val+1)%B,
      lt_of_lt_of_le (Nat.mod_lt _ (by have := model.ownerEntrySequence_length_ge_eleven; omega)) hB⟩
    e previous = model.boundaryCycleSiteIndex i ∧
      e following = model.boundaryCycleSiteIndex
        (model.nextEntryIndex (model.nextEntryIndex i)) := by
  let B := model.ownerEntrySequence.length
  have hpos : 0 < B := by dsimp [B]; have := model.ownerEntrySequence_length_ge_eleven; omega
  have hprev : (model.previousEntryIndex i).val = (i.val+B-1)%B := by
    by_cases hz : i.val = 0
    · have hlt : B-1 < B := by omega
      simp [CyclicBoundaryOwnerWalk.previousEntryIndex, hz, Nat.mod_eq_of_lt hlt]
      rfl
    · have hlt : i.val-1 < B := by have := i.isLt; omega
      have heq : i.val+B-1 = (i.val-1)+B := by omega
      simp [CyclicBoundaryOwnerWalk.previousEntryIndex, hz, heq, Nat.mod_eq_of_lt hlt]
  have hidx (j : Fin B) :
      e ⟨j.val, lt_of_lt_of_le j.isLt hB⟩ =
        model.boundaryCycleSiteIndex (model.nextEntryIndex j) := by
    apply model.normalized_cover_and_private.2.2.2
    exact (hfirst j).trans (model.anchorOwner_eq_center j)
  let previous : Fin 16 := ⟨(i.val+B-1)%B, lt_of_lt_of_le (Nat.mod_lt _ hpos) hB⟩
  let following : Fin 16 := ⟨(i.val+1)%B, lt_of_lt_of_le (Nat.mod_lt _ hpos) hB⟩
  have hp : previous = ⟨(model.previousEntryIndex i).val,
      lt_of_lt_of_le (model.previousEntryIndex i).isLt hB⟩ := by
    apply Fin.ext
    exact hprev.symm
  have hn : following = ⟨(model.nextEntryIndex i).val,
      lt_of_lt_of_le (model.nextEntryIndex i).isLt hB⟩ := by
    apply Fin.ext
    rfl
  change e previous = model.boundaryCycleSiteIndex i ∧
    e following = model.boundaryCycleSiteIndex (model.nextEntryIndex (model.nextEntryIndex i))
  constructor
  · rw [hp, hidx, model.nextEntryIndex_previousEntryIndex]
  · rw [hn, hidx]

end
end DiskCovering.N16.Lower.Classification

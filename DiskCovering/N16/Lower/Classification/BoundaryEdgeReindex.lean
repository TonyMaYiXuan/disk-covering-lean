module

public import DiskCovering.N16.Lower.Classification.AlignedSites
public import DiskCovering.N16.Lower.Classification.EulerFace

@[expose] public section

/-! Relate boundary edges in the anchor-aligned slots to the real owner ring. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model

noncomputable section

theorem CyclicBoundaryOwnerWalk.reindexed_boundary_edge_iff
    {r : ℝ} {centers : Fin 16 → Point}
    (model : CyclicBoundaryOwnerWalk 16 r centers) (e : Fin 16 ≃ Fin 16)
    (hB : model.ownerEntrySequence.length ≤ 16)
    (hfirst : ∀ i : Fin model.ownerEntrySequence.length,
      normalizedCoverCenters model (e ⟨i.val, lt_of_lt_of_le i.isLt hB⟩) = model.anchorOwner i)
    (u v : Fin 16) :
    IsBoundaryEdge model.ownerEntrySequence.length u.val v.val ↔
      ({e u,e v} : Finset (Fin 16)) ∈ model.boundaryEdges := by
  classical
  let B := model.ownerEntrySequence.length
  let b := model.boundaryCycleSiteIndex
  let nextIndex := model.nextEntryIndex
  let slot : Fin B → Fin 16 := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hB⟩
  have hnext (i : Fin B) : Model.next i = nextIndex i := by apply Fin.ext; rfl
  have hidx (i : Fin B) : e (slot i) = b (nextIndex i) := by
    apply model.normalized_cover_and_private.2.2.2
    exact (hfirst i).trans (model.anchorOwner_eq_center i)
  constructor
  · rintro ⟨i, h | h⟩
    · have hu : u = slot i := Fin.ext h.1
      have hv : v = slot (nextIndex i) := Fin.ext (by simpa [slot, ←hnext i] using h.2)
      rw [hu, hv, hidx, hidx]
      apply Finset.mem_image.mpr
      exact ⟨nextIndex i, Finset.mem_univ _, rfl⟩
    · have hv : v = slot i := Fin.ext h.1
      have hu : u = slot (nextIndex i) := Fin.ext (by simpa [slot, ←hnext i] using h.2)
      rw [hu, hv, hidx, hidx, Finset.pair_comm]
      apply Finset.mem_image.mpr
      exact ⟨nextIndex i, Finset.mem_univ _, rfl⟩
  · intro hboundary
    have hne : u ≠ v := by
      intro heq
      subst v
      have hedge := model.boundaryEdges_subset_voronoiEdges hboundary
      have hcard := ((mem_voronoiEdges_iff centers _).mp hedge).1
      simp at hcard
    change ({e u,e v} : Finset (Fin 16)) ∈ Finset.univ.image
      (fun j : Fin B => ({b j,b (nextIndex j)} : Finset (Fin 16))) at hboundary
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hboundary
    let i := model.previousEntryIndex j
    have hnj : nextIndex i = j := model.nextEntryIndex_previousEntryIndex j
    have hi1 : e (slot i) = b j := by rw [hidx, hnj]
    have hi2 : e (slot (nextIndex i)) = b (nextIndex j) := by rw [hidx, hnj]
    have hu : e u = b j ∨ e u = b (nextIndex j) := by
      have : e u ∈ ({b j,b (nextIndex j)} : Finset (Fin 16)) := by rw [hj]; simp
      simpa using this
    have hv : e v = b j ∨ e v = b (nextIndex j) := by
      have : e v ∈ ({b j,b (nextIndex j)} : Finset (Fin 16)) := by rw [hj]; simp
      simpa using this
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact (hne (e.injective (hu.trans hv.symm))).elim
    · have hu' : u = slot i := e.injective (hu.trans hi1.symm)
      have hv' : v = slot (nextIndex i) := e.injective (hv.trans hi2.symm)
      refine ⟨i, Or.inl ⟨?_, ?_⟩⟩
      · simpa [slot] using congrArg Fin.val hu'
      · simpa [slot, hnext i] using congrArg Fin.val hv'
    · have hv' : v = slot i := e.injective (hv.trans hi1.symm)
      have hu' : u = slot (nextIndex i) := e.injective (hu.trans hi2.symm)
      refine ⟨i, Or.inr ⟨?_, ?_⟩⟩
      · simpa [slot] using congrArg Fin.val hv'
      · simpa [slot, hnext i] using congrArg Fin.val hu'
    · exact (hne (e.injective (hu.trans hv.symm))).elim

end
end DiskCovering.N16.Lower.Classification

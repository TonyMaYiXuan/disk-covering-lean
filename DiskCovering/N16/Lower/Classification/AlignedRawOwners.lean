module

public import DiskCovering.N16.Lower.Classification.AlignedSites

@[expose] public section

/-! Boundary ownership of an original site agrees with its aligned slot,
without changing the circle or the actual Voronoi configuration. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter length sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.N16.Root

noncomputable section

theorem CyclicBoundaryOwnerWalk.raw_boundary_owner_iff_aligned
    {r : ℝ} {centers : Fin 16 → Point}
    (model : CyclicBoundaryOwnerWalk 16 r centers) (e : Fin 16 ≃ Fin 16)
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (hB : model.ownerEntrySequence.length ≤ 16)
    (hfirst : ∀ i : Fin model.ownerEntrySequence.length,
      normalizedCoverCenters model (e ⟨i.val, lt_of_lt_of_le i.isLt hB⟩) = model.anchorOwner i)
    (v : Fin 16) :
    (∃ p : Point, sqNorm p = 1 ∧ VoronoiCell centers (e v) p) ↔
      v.val < model.ownerEntrySequence.length := by
  let turn := -(model.entryTurn ⟨0, by
    have h := model.ownerEntrySequence_length_ge_eleven; omega⟩)
  let c := fun j => normalizedCoverCenters model (e j)
  have hcell (p : Point) : VoronoiCell c v (rotatePoint turn p) ↔
      VoronoiCell centers (e v) p := by
    have hreindex : VoronoiCell c v (rotatePoint turn p) ↔
        VoronoiCell (normalizedCoverCenters model) (e v) (rotatePoint turn p) := by
      constructor
      · intro h
        refine ⟨h.1, ?_⟩
        intro j
        simpa [c] using h.2 (e.symm j)
      · intro h
        exact ⟨h.1, fun j => h.2 (e j)⟩
    refine hreindex.trans ?_
    change VoronoiCell (fun j => rotatePoint turn (centers j)) (e v)
      (rotatePoint turn p) ↔ _
    exact rotatePoint_voronoi turn centers (e v) p
  have haligned := model.reindexed_boundary_owners e hnoBoundary hB hfirst v
  constructor
  · rintro ⟨p, hp, hc⟩
    apply haligned.mp
    exact ⟨rotatePoint turn p, by simpa [sqNorm_rotatePoint] using hp, (hcell p).mpr hc⟩
  · intro hv
    obtain ⟨p, hp, hc⟩ := haligned.mpr hv
    refine ⟨rotatePoint (-turn) p, by simpa [sqNorm_rotatePoint] using hp, ?_⟩
    apply (hcell (rotatePoint (-turn) p)).mp
    rw [rotatePoint_inverse]
    exact hc

end
end DiskCovering.N16.Lower.Classification

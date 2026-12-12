module

public import DiskCovering.N16.Lower.Classification.CanonicalIncidentFaces
public import DiskCovering.N16.Lower.Classification.FaceReindex
public import DiskCovering.N16.Lower.Classification.AlignedSites

@[expose] public section

/-! Transport the actual raw incident-face sets to canonical face rows of
the same rotated and anchor-aligned 16-center configuration. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular)

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model

noncomputable section

theorem CyclicBoundaryOwnerWalk.canonical_incident_faces_reindex
    {r : ℝ} {centers : Fin 16 → Point}
    (model : CyclicBoundaryOwnerWalk 16 r centers) (e : Fin 16 ≃ Fin 16)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (v : Fin 16) :
    (((canonicalFaces (fun i => normalizedCoverCenters model (e i))).filter
        (fun f => decide (v.val ∈ faceVertices f))).map faceVertices).toFinset =
      ((voronoiFaces centers).filter (fun s => e v ∈ s)).image
        (fun s => (s.map e.symm.toEmbedding).image Fin.val) := by
  classical
  let c := fun i => normalizedCoverCenters model (e i)
  let turn := -(model.entryTurn ⟨0, by
    have h := model.ownerEntrySequence_length_ge_eleven; omega⟩)
  have hdata := model.reindexed_normalized_data e hnoThree hnoFour hnoBoundary
  have hnThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (c i) (c j) (c k) ≠ 0 := by
    intro i j k hij hjk hik
    exact hdata.2.2.2.no_three i j k hij hjk hik
  have hfaces (s : Finset (Fin 16)) :
      s ∈ voronoiFaces c ↔ s.map e.toEmbedding ∈ voronoiFaces centers := by
    change s ∈ voronoiFaces (fun j => rotatePoint turn (centers (e j))) ↔ _
    exact voronoiFaces_rotate_reindex_iff centers turn e s
  rw [canonicalFaces_incident_vertices hnThree]
  ext vertices
  constructor
  · intro hv
    obtain ⟨s, hs, hvertices⟩ := Finset.mem_image.mp hv
    obtain ⟨hsface, hsmem⟩ := Finset.mem_filter.mp hs
    let raw := s.map e.toEmbedding
    have hraw : raw ∈ voronoiFaces centers := (hfaces s).mp hsface
    have hrawmem : e v ∈ raw := Finset.mem_map.mpr ⟨v, hsmem, rfl⟩
    have hback : raw.map e.symm.toEmbedding = s := by
      ext j
      simp [raw]
    refine Finset.mem_image.mpr ⟨raw, Finset.mem_filter.mpr ⟨hraw, hrawmem⟩, ?_⟩
    rw [hback]
    exact hvertices
  · intro hv
    obtain ⟨raw, hraw, hvertices⟩ := Finset.mem_image.mp hv
    obtain ⟨hrawface, hrawmem⟩ := Finset.mem_filter.mp hraw
    let s := raw.map e.symm.toEmbedding
    have hback : s.map e.toEmbedding = raw := by
      ext j
      simp [s]
    have hsface : s ∈ voronoiFaces c := (hfaces s).mpr (by simpa [hback] using hrawface)
    have hsmem : v ∈ s := Finset.mem_map.mpr ⟨e v, hrawmem, e.symm_apply_apply v⟩
    exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hsface, hsmem⟩, hvertices⟩

end
end DiskCovering.N16.Lower.Classification

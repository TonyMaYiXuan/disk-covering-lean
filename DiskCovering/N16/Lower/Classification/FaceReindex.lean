module

public import DiskCovering.N16.Lower.Classification.RotateConfiguration
public import DiskCovering.N16.Lower.Classification.Edge

@[expose] public section

/-! Rotation and a bijective site reindexing preserve actual Voronoi faces
and pair-face multiplicities. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.N16.Root

noncomputable section

private theorem reindex_cell (centers : Fin 16 → Point) (e : Fin 16 ≃ Fin 16)
    (i : Fin 16) (p : Point) :
    VoronoiCell (fun j => centers (e j)) i p ↔ VoronoiCell centers (e i) p := by
  constructor
  · intro h
    exact ⟨h.1, fun j => by simpa using h.2 (e.symm j)⟩
  · intro h
    exact ⟨h.1, fun j => h.2 (e j)⟩

private theorem rotated_reindexed_cell (centers : Fin 16 → Point)
    (turn : ℝ) (e : Fin 16 ≃ Fin 16) (i : Fin 16) (p : Point) :
    VoronoiCell (fun j => rotatePoint turn (centers (e j))) i (rotatePoint turn p) ↔
      VoronoiCell centers (e i) p := by
  exact (reindex_cell (fun j => rotatePoint turn (centers j)) e i
    (rotatePoint turn p)).trans (rotatePoint_voronoi turn centers (e i) p)

/-- A face in the rotated site coordinates is exactly the face obtained by
transporting its labels back through the same site equivalence. -/
theorem voronoiFaces_rotate_reindex_iff (centers : Fin 16 → Point)
    (turn : ℝ) (e : Fin 16 ≃ Fin 16) (s : Finset (Fin 16)) :
    s ∈ voronoiFaces (fun j => rotatePoint turn (centers (e j))) ↔
      s.map e.toEmbedding ∈ voronoiFaces centers := by
  classical
  rw [mem_voronoiFaces_iff, mem_voronoiFaces_iff, Finset.card_map]
  constructor
  · rintro ⟨hcard, p, hp⟩
    refine ⟨hcard, rotatePoint (-turn) p, ?_⟩
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    apply (rotated_reindexed_cell centers turn e j (rotatePoint (-turn) p)).mp
    simpa [rotatePoint_inverse] using hp j hj
  · rintro ⟨hcard, p, hp⟩
    refine ⟨hcard, rotatePoint turn p, ?_⟩
    intro i hi
    apply (rotated_reindexed_cell centers turn e i p).mpr
    exact hp (e i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩)

private def transportFace (e : Fin 16 ≃ Fin 16) : Finset (Fin 16) ↪ Finset (Fin 16) :=
  ⟨fun s => s.map e.toEmbedding, Finset.map_injective e.toEmbedding⟩

private theorem transportFace_inverse (e : Fin 16 ≃ Fin 16) (s : Finset (Fin 16)) :
    (s.map e.symm.toEmbedding).map e.toEmbedding = s := by
  classical
  ext i
  simp

theorem voronoiFaces_rotate_reindex_card (centers : Fin 16 → Point)
    (turn : ℝ) (e : Fin 16 ≃ Fin 16) :
    (voronoiFaces (fun j => rotatePoint turn (centers (e j)))).card =
      (voronoiFaces centers).card := by
  classical
  let c := fun j => rotatePoint turn (centers (e j))
  have himage : (voronoiFaces c).map (transportFace e) = voronoiFaces centers := by
    ext s
    constructor
    · intro hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hs
      exact (voronoiFaces_rotate_reindex_iff centers turn e t).mp ht
    · intro hs
      let t := s.map e.symm.toEmbedding
      have htmap : t.map e.toEmbedding = s := transportFace_inverse e s
      apply Finset.mem_map.mpr
      refine ⟨t, ?_, htmap⟩
      apply (voronoiFaces_rotate_reindex_iff centers turn e t).mpr
      simpa [htmap] using hs
  have hcard : ((voronoiFaces c).map (transportFace e)).card =
      (voronoiFaces c).card := Finset.card_map (transportFace e)
  rw [himage] at hcard
  exact hcard.symm

theorem voronoiPairFaces_rotate_reindex_card (centers : Fin 16 → Point)
    (turn : ℝ) (e : Fin 16 ≃ Fin 16) (i j : Fin 16) :
    (voronoiPairFaces (fun k => rotatePoint turn (centers (e k))) i j).card =
      (voronoiPairFaces centers (e i) (e j)).card := by
  classical
  let c := fun k => rotatePoint turn (centers (e k))
  have himage : (voronoiPairFaces c i j).map (transportFace e) =
      voronoiPairFaces centers (e i) (e j) := by
    ext s
    constructor
    · intro hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hs
      have ht' : t ∈ voronoiFaces c ∧ i ∈ t ∧ j ∈ t := by
        simpa [voronoiPairFaces, Geometry.UnitDiskVoronoi.voronoiPairFaces] using ht
      have hs' : t.map e.toEmbedding ∈ voronoiFaces centers ∧
          e i ∈ t.map e.toEmbedding ∧ e j ∈ t.map e.toEmbedding := by
        exact ⟨(voronoiFaces_rotate_reindex_iff centers turn e t).mp ht'.1,
          Finset.mem_map.mpr ⟨i, ht'.2.1, rfl⟩,
          Finset.mem_map.mpr ⟨j, ht'.2.2, rfl⟩⟩
      change t.map e.toEmbedding ∈
        (voronoiFaces centers).filter (fun s => e i ∈ s ∧ e j ∈ s)
      exact Finset.mem_filter.mpr hs'
    · intro hs
      have hs' : s ∈ voronoiFaces centers ∧ e i ∈ s ∧ e j ∈ s := by
        simpa [voronoiPairFaces, Geometry.UnitDiskVoronoi.voronoiPairFaces] using hs
      let t := s.map e.symm.toEmbedding
      have htmap : t.map e.toEmbedding = s := transportFace_inverse e s
      have hti : i ∈ t := by
        apply Finset.mem_map.mpr
        exact ⟨e i, hs'.2.1, e.symm_apply_apply i⟩
      have htj : j ∈ t := by
        apply Finset.mem_map.mpr
        exact ⟨e j, hs'.2.2, e.symm_apply_apply j⟩
      have ht : t ∈ voronoiPairFaces c i j := by
        have hface : t ∈ voronoiFaces c :=
          (voronoiFaces_rotate_reindex_iff centers turn e t).mpr (by simpa [htmap] using hs'.1)
        simpa [voronoiPairFaces, Geometry.UnitDiskVoronoi.voronoiPairFaces] using
          And.intro hface (And.intro hti htj)
      exact Finset.mem_map.mpr ⟨t, ht, htmap⟩
  have hcard : ((voronoiPairFaces c i j).map (transportFace e)).card =
      (voronoiPairFaces c i j).card := Finset.card_map (transportFace e)
  rw [himage] at hcard
  exact hcard.symm

end
end DiskCovering.N16.Lower.Classification

module

public import DiskCovering.N17.Lower.Classification.Normalization
public import DiskCovering.Geometry.Radial.BoundaryFaceIncidence
public import DiskCovering.Geometry.Radial.RadialFaceExtension
public import DiskCovering.Geometry.Radial.RadialBoundaryAdjacency
public import DiskCovering.Geometry.UnitDiskVoronoi.Orientation

@[expose] public section

/-! Exact incidence of the complete real Voronoi face set.

The single-face pairs are precisely the pairs meeting the clipping circle;
the actual owner cycle identifies them without a supplied triangulation.
All other nonempty shared cells have two different actual faces.
-/

namespace DiskCovering.N17.Lower.Classification.PreparedCover
open Geometry.Basic (sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open Geometry.UnitDiskVoronoi
open Geometry.Radial.UnitDiskVoronoi.BoundaryFaceIncidence
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open Geometry.Radial.UnitDiskVoronoi.RadialFaceExtension

noncomputable section

variable {ρ : ℝ} (G : PreparedCover ρ)

def BoundaryPair (i j : Fin 17) : Prop :=
  ∃ q, sqNorm q = 1 ∧ VoronoiCell G.centers i q ∧ VoronoiCell G.centers j q

theorem boundaryPair_iff_neighbors {i j : Fin 17} (hij : i ≠ j) :
    G.BoundaryPair i j ↔ ∃ k : Fin G.boundary.count,
      (i = G.boundary.owner k ∧ j = G.boundary.owner (G.next k)) ∨
      (j = G.boundary.owner k ∧ i = G.boundary.owner (G.next k)) := by
  constructor
  · rintro ⟨q, hq, hqi, hqj⟩
    obtain ⟨k, hk⟩ := G.boundary.shared_unit_point_is_switch G.normalized hij hq hqi hqj
    rw [hk] at hqi hqj
    have hki : VoronoiCell G.centers i (G.anchor k) := hqi
    have hkj : VoronoiCell G.centers j (G.anchor k) := hqj
    refine ⟨k, ?_⟩
    rcases G.anchor_owners k i hki with hi | hi <;>
      rcases G.anchor_owners k j hkj with hj | hj
    · exact (hij (hi.trans hj.symm)).elim
    · exact Or.inl ⟨hi, hj⟩
    · exact Or.inr ⟨hj, hi⟩
    · exact (hij (hi.trans hj.symm)).elim
  · rintro ⟨k, h | h⟩
    · rcases h with ⟨rfl, rfl⟩
      exact ⟨G.anchor k, G.anchor_unit k, G.anchor_left_cell k, G.anchor_right_cell k⟩
    · rcases h with ⟨rfl, rfl⟩
      exact ⟨G.anchor k, G.anchor_unit k, G.anchor_right_cell k, G.anchor_left_cell k⟩

theorem boundary_pair_face_exists {i j : Fin 17} (hij : i ≠ j)
    (hp : G.BoundaryPair i j) : ∃ f : G.Face, i ∈ f.val ∧ j ∈ f.val := by
  obtain ⟨p, hp, hpi, hpj⟩ := hp
  obtain ⟨q, k, _, hki, hkj, hqi, hqj, hqk⟩ :=
    boundary_switch_has_inner_triple G.normalized G.radius_lt_half hij hp hpi hpj
  obtain ⟨f, hf, _⟩ := triple_voronoi_tie_mem_faces G.centers
    G.normalized.no_three_collinear hij hkj.symm hki.symm hqi hqj hqk
  exact ⟨f, by rw [hf]; simp, by rw [hf]; simp⟩

theorem boundary_pair_face_unique {i j : Fin 17} (hij : i ≠ j)
    (hp : G.BoundaryPair i j) (f g : G.Face)
    (hif : i ∈ f.val) (hjf : j ∈ f.val) (hig : i ∈ g.val) (hjg : j ∈ g.val) : f = g := by
  obtain ⟨p, hp, hpi, hpj⟩ := hp
  exact Geometry.Radial.UnitDiskVoronoi.BoundaryFaceIncidence.boundary_pair_face_unique
    G.normalized hij hp hpi hpj f g hif hjf hig hjg

theorem boundary_pair_card_one {i j : Fin 17} (hij : i ≠ j)
    (hp : G.BoundaryPair i j) : (voronoiPairFaces G.centers i j).card = 1 := by
  classical
  obtain ⟨f, hif, hjf⟩ := G.boundary_pair_face_exists hij hp
  apply Finset.card_eq_one.mpr
  refine ⟨f.val, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
  · simp [voronoiPairFaces, f.prop, hif, hjf]
  · intro s hs
    have hs' : s ∈ voronoiFaces G.centers ∧ i ∈ s ∧ j ∈ s := by
      simpa [voronoiPairFaces] using hs
    let g : G.Face := ⟨s, hs'.1⟩
    exact congrArg Subtype.val (G.boundary_pair_face_unique hij hp g f
      hs'.2.1 hs'.2.2 hif hjf)

theorem adjacent_pair_face_exists {i j : Fin 17}
    (hedge : VoronoiAdjacent G.centers i j) : ∃ f : G.Face, i ∈ f.val ∧ j ∈ f.val := by
  obtain ⟨q, _, hqi, hqj, hcase, _⟩ := voronoiDualGraph_edge_extrema_types
    G.centers G.normalized.distinct G.normalized.no_three_collinear hedge
  rcases hcase with hunit | ⟨f, hi, hj, _⟩
  · exact G.boundary_pair_face_exists hedge.1 ⟨q, hunit, hqi, hqj⟩
  · exact ⟨f, hi, hj⟩

theorem nonboundary_pair_card_two {i j : Fin 17}
    (hedge : VoronoiAdjacent G.centers i j) (hn : ¬ G.BoundaryPair i j) :
    (voronoiPairFaces G.centers i j).card = 2 := by
  classical
  obtain ⟨f, hif, hjf⟩ := G.adjacent_pair_face_exists hedge
  have hcase := face_pair_boundary_or_second G.normalized f hif hjf hedge.1
  obtain ⟨g, hgf, hig, hjg⟩ := hcase.resolve_left hn
  have hne : f.val ≠ g.val := by
    intro h
    exact hgf (Subtype.ext h.symm)
  have hsub : ({f.val, g.val} : Finset (Finset (Fin 17))) ⊆
      voronoiPairFaces G.centers i j := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · simp [voronoiPairFaces, f.prop, hif, hjf]
    · simp [voronoiPairFaces, g.prop, hig, hjg]
  have hlo := Finset.card_le_card hsub
  have hhi := G.pair_face_card_le_two hedge.1
  have hcard : ({f.val, g.val} : Finset (Finset (Fin 17))).card = 2 := by simp [hne]
  rw [hcard] at hlo
  omega

/-- The reduced positive face boundary has exactly the geometric clipping
boundary as its unoriented support.  Neither Euler nor a disk topology
premise is needed for this identification. -/
theorem directed_boundary_iff_unit {i j : Fin 17} (hij : i ≠ j) :
    ((i, j) ∈ actualDirectedBoundary (Finset.univ : Finset G.Face) ∨
      (j, i) ∈ actualDirectedBoundary (Finset.univ : Finset G.Face)) ↔
      G.BoundaryPair i j := by
  classical
  have forward {u v : Fin 17} (huv : u ≠ v)
      (he : (u, v) ∈ actualDirectedBoundary (Finset.univ : Finset G.Face)) :
      G.BoundaryPair u v := by
    have hkeep := Finset.mem_filter.mp he
    obtain ⟨f, _, hef⟩ := Finset.mem_biUnion.mp hkeep.1
    have hpair := (f.positive_edge_iff_pair (u, v) huv).mp (Or.inl hef)
    rcases face_pair_boundary_or_second G.normalized f hpair.1 hpair.2 huv with hp | hs
    · exact hp
    · obtain ⟨g, hgf, hig, hjg⟩ := hs
      rcases (g.positive_edge_iff_pair (u, v) huv).mpr ⟨hig, hjg⟩ with hg | hg
      · exact (hgf (positive_actual_edge_unique G.normalized.distinct
          G.normalized.no_three_collinear G.normalized.no_four_cocircular
          G.normalized.no_boundary_circumcenter g f (u, v) hg hef)).elim
      · exact (hkeep.2 (Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, hg⟩)).elim
  constructor
  · intro h
    rcases h with h | h
    · exact forward hij h
    · obtain ⟨q, hq, hqj, hqi⟩ := forward hij.symm h
      exact ⟨q, hq, hqi, hqj⟩
  · intro hp
    obtain ⟨f, hif, hjf⟩ := G.boundary_pair_face_exists hij hp
    have keep {u v : Fin 17} (huv : u ≠ v) (hpair : G.BoundaryPair u v)
        (huf : u ∈ f.val) (hvf : v ∈ f.val) (he : (u, v) ∈ f.positiveEdges) :
        (u, v) ∈ actualDirectedBoundary (Finset.univ : Finset G.Face) := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ _, he⟩, ?_⟩
      intro hrev
      obtain ⟨g, _, hg⟩ := Finset.mem_biUnion.mp hrev
      have hmem := (g.positive_edge_iff_pair (u, v) huv).mp (Or.inr hg)
      have hgf := G.boundary_pair_face_unique huv hpair g f hmem.1 hmem.2 huf hvf
      subst g
      exact f.positive_edge_not_reverse (u, v) he hg
    rcases (f.positive_edge_iff_pair (i, j) hij).mpr ⟨hif, hjf⟩ with he | he
    · exact Or.inl (keep hij hp hif hjf he)
    · have hpr : G.BoundaryPair j i := by
        obtain ⟨q, hq, hqi, hqj⟩ := hp
        exact ⟨q, hq, hqj, hqi⟩
      exact Or.inr (keep hij.symm hpr hjf hif he)

end
end DiskCovering.N17.Lower.Classification.PreparedCover

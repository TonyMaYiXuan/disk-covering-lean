module

public import DiskCovering.N27.Lower.Classification.OrientedBoundary
public import DiskCovering.N27.Lower.Geometry.Bundle00
public import DiskCovering.N27.Lower.Classification.Bundle01
public import DiskCovering.Geometry.Circle.QuadrilateralRegion

@[expose] public section

open DiskCovering.N27.Root (upperRadius)

section
/-!
# The actual directed boundary of all block faces

All faces are extracted from the original center family.  Opposite internal
edges cancel.  Every remaining edge has a second actual face with a true
owner as its third site, and the resulting balanced boundary contains a
simple physical directed cycle.  Its chosen vertices do not repeat and
nonincident closed segments do not cross.

This constructs actual cycles; it does not yet identify one of them as the
unique outer shell containing the entire block and the origin.
-/

namespace DiskCovering.N27.Lower.Classification
open DiskCovering.Geometry.Basic (blend cross length)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators

noncomputable section
set_option maxHeartbeats 0

/-- Positive total weight retains a positive simple cycle.  Removing a
nonpositive cycle preserves positive total weight and strict finite descent. -/
theorem exists_positive_weight_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (w : V → V → ℝ)
    (hbal : Balanced E) (hsum : 0 < ∑ e ∈ E, w e.1 e.2) :
    ∃ c : SimpleCycle E, 0 < ∑ i : Fin c.length,
      w (c.vertex i) (c.vertex (finRotate c.length i)) := by
  classical
  revert hbal hsum
  induction E using Finset.strongInduction with
  | H E ih =>
    intro hbal hsum
    have hne : E.Nonempty := by
      by_contra hnot
      have he : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnot
      simp [he] at hsum
    obtain ⟨c⟩ := exists_simpleCycle hbal hne
    by_cases hc : 0 < ∑ i : Fin c.length,
        w (c.vertex i) (c.vertex (finRotate c.length i))
    · exact ⟨c, hc⟩
    · have hnonpos : (∑ e ∈ c.edges, w e.1 e.2) ≤ 0 := by
        rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.SimpleCycle.edges, Finset.sum_image c.edge_map_injective.injOn]
        exact le_of_not_gt hc
      have hremaining : 0 < ∑ e ∈ E \ c.edges, w e.1 e.2 := by
        rw [Finset.sum_sdiff_eq_sub c.edges_subset]
        linarith
      obtain ⟨d, hd⟩ := ih (E \ c.edges)
        (Finset.sdiff_ssubset c.edges_subset c.edges_nonempty)
        (balanced_sdiff hbal c.balanced c.edges_subset) hremaining
      exact ⟨⟨d.length, d.length_pos, d.vertex, d.vertex_injective,
        fun i => (Finset.mem_sdiff.mp (d.edge_mem i)).1⟩, hd⟩

namespace ActualCompetitor

variable {R : ℝ} (C : ActualCompetitor R)

def blockFaces : Finset C.Face := Finset.univ.filter fun f => f.val ⊆ C.block

theorem mem_blockFaces (f : C.Face) : f ∈ C.blockFaces ↔ f.val ⊆ C.block := by
  classical
  simp [blockFaces]

theorem blockFaces_nonempty : C.blockFaces.Nonempty := by
  classical
  have hrootI : C.originLabel ∉ unitBoundaryCells C.centers :=
    mem_interiorSites.mp C.root.property
  obtain ⟨j, hj⟩ := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors_nonempty
    C.prepared.private_points C.originLabel hrootI
  obtain ⟨f, hrootf, _hjf⟩ := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbor_has_face
    C.prepared.normalizedCover hrootI hj
  refine ⟨f, (C.mem_blockFaces f).mpr ?_⟩
  intro i hi
  by_cases hir : i = C.originLabel
  · simpa only [hir] using C.originLabel_mem_block
  · apply C.cutData.deep_neighbors C.originLabel C.originLabel_mem_block
      (Finset.mem_sdiff.mp C.originLabel_deep).2 i
    exact C.face_adjacency f hrootf hi (Ne.symm hir)

def blockBoundary : Finset (Fin C.siteCount × Fin C.siteCount) :=
  actualDirectedBoundary C.blockFaces

theorem blockBoundary_balanced : Balanced C.blockBoundary := by
  intro v
  exact actualDirectedBoundary_balanced C.prepared.general_position.injective
    C.prepared.general_position.no_three C.prepared.general_position.no_four
    C.prepared.general_position.no_boundary_three C.blockFaces v

theorem blockBoundary_no_self (i : Fin C.siteCount) : (i, i) ∉ C.blockBoundary := by
  intro hi
  exact (actualDirectedBoundary_simple C.prepared.general_position.no_three
    C.blockFaces).1 (i, i) hi rfl

theorem blockBoundary_no_reverse (i j : Fin C.siteCount)
    (hij : (i, j) ∈ C.blockBoundary) : (j, i) ∉ C.blockBoundary :=
  (actualDirectedBoundary_simple C.prepared.general_position.no_three
    C.blockFaces).2 (i, j) hij

theorem blockBoundary_internal_face {i j : Fin C.siteCount}
    (hij : (i, j) ∈ C.blockBoundary) :
    i ≠ j ∧ i ∈ C.block ∧ j ∈ C.block ∧
      ∃ f ∈ C.blockFaces, (i, j) ∈ ActualFaceGeometry.Face.positiveEdges f := by
  have he := Finset.mem_filter.mp hij
  obtain ⟨f, hf, hef⟩ := Finset.mem_biUnion.mp he.1
  obtain ⟨hne, k, _hik, _hjk, hif, hjf, _hkf, _hside⟩ :=
    ActualFaceGeometry.Face.positive_edge_side C.prepared.general_position.no_three
      f (i, j) hef
  have hsub := (C.mem_blockFaces f).mp hf
  exact ⟨hne, hsub hif, hsub hjf, f, hf, hef⟩

theorem blockBoundary_adjacent {i j : Fin C.siteCount}
    (hij : (i, j) ∈ C.blockBoundary) : VoronoiAdjacent C.centers i j := by
  obtain ⟨hne, _hi, _hj, f, _hf, hef⟩ := C.blockBoundary_internal_face hij
  have hmem := (ActualFaceGeometry.Face.positive_edge_iff_pair f (i, j) hne).mp
    (Or.inl hef)
  exact C.face_adjacency f hmem.1 hmem.2 hne

/-- Each uncanceled block edge has an ACTUAL second face.  The third site
lies outside the block and is therefore one of the true boundary owners. -/
theorem blockBoundary_external_face {i j : Fin C.siteCount}
    (hij : (i, j) ∈ C.blockBoundary) :
    ∃ g : C.Face, ∃ o : Fin C.siteCount,
      i ∈ g.val ∧ j ∈ g.val ∧ o ∈ g.val ∧ o ∉ C.block ∧ o ∈ C.owners := by
  classical
  obtain ⟨hne, hiB, hjB, f, _hf, hef⟩ := C.blockBoundary_internal_face hij
  have hmem := (ActualFaceGeometry.Face.positive_edge_iff_pair f (i, j) hne).mp
    (Or.inl hef)
  obtain ⟨g, hgf, hig, hjg⟩ := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_edge_second_face
    C.prepared.normalizedCover (mem_interiorSites.mp (C.block_subset_nonowners hiB))
    f hmem.1 hmem.2 hne
  have hgoutside : g ∉ C.blockFaces := by
    intro hg
    rcases (ActualFaceGeometry.Face.positive_edge_iff_pair g (i, j) hne).mpr
        ⟨hig, hjg⟩ with hsame | hrev
    · exact hgf (positive_actual_edge_unique C.prepared.general_position.injective
        C.prepared.general_position.no_three C.prepared.general_position.no_four
        C.prepared.general_position.no_boundary_three g f (i, j) hsame hef)
    · exact (Finset.mem_filter.mp hij).2 (Finset.mem_biUnion.mpr ⟨g, hg, hrev⟩)
  obtain ⟨o, hog, hoi, hoj⟩ := face_exists_third_label g i j
  have hooutside : o ∉ C.block := by
    intro hoB
    apply hgoutside
    apply (C.mem_blockFaces g).mpr
    have hgval := ActualFaceGeometry.Face.eq_three_members g hne hoi.symm hoj.symm
      hig hjg hog
    rw [hgval]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  exact ⟨g, o, hig, hjg, hog, hooutside,
    C.external_face_third_is_owner g hig hjg hog hiB hjB hne hooutside⟩

theorem blockBoundary_interface {i j : Fin C.siteCount}
    (hij : (i, j) ∈ C.blockBoundary) :
    i ∈ C.interfaceShell ∧ j ∈ C.interfaceShell := by
  classical
  obtain ⟨_hne, hiB, hjB, _⟩ := C.blockBoundary_internal_face hij
  obtain ⟨f, o, hif, hjf, hof, hout, ho⟩ := C.blockBoundary_external_face hij
  have hio : i ≠ o := by intro he; exact hout (he ▸ hiB)
  have hjo : j ≠ o := by intro he; exact hout (he ▸ hjB)
  constructor
  · exact Finset.mem_inter.mpr ⟨hiB, Finset.mem_filter.mpr
      ⟨C.block_subset_nonowners hiB, o, ho, C.face_adjacency f hif hof hio⟩⟩
  · exact Finset.mem_inter.mpr ⟨hjB, Finset.mem_filter.mpr
      ⟨C.block_subset_nonowners hjB, o, ho, C.face_adjacency f hjf hof hjo⟩⟩

theorem blockBoundary_edge_far {i j : Fin C.siteCount}
    (hij : (i, j) ∈ C.blockBoundary) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    upperRadius < length (blend t (C.centers i) (C.centers j)) := by
  obtain ⟨hne, hi, hj, _⟩ := C.blockBoundary_internal_face hij
  obtain ⟨f, o, hif, hjf, hof, hout, _ho⟩ := C.blockBoundary_external_face hij
  exact C.external_face_edge_barrier f hif hjf hof hi hj hne hout ht0 ht1

theorem blockBoundary_area_positive :
    0 < ∑ e ∈ C.blockBoundary, cross (C.centers e.1) (C.centers e.2) := by
  have hsum := actualDirectedBoundary_sum C.prepared.general_position.injective
    C.prepared.general_position.no_three C.prepared.general_position.no_four
    C.prepared.general_position.no_boundary_three C.blockFaces
    (fun e => cross (C.centers e.1) (C.centers e.2))
    (fun e => by dsimp [cross]; ring)
  change 0 < ∑ e ∈ actualDirectedBoundary C.blockFaces,
    cross (C.centers e.1) (C.centers e.2)
  rw [hsum]
  exact Finset.sum_pos
    (fun f _ => ActualFaceGeometry.Face.positive_edges_area
      C.prepared.general_position.no_three f) C.blockFaces_nonempty

theorem blockBoundary_simple_cycle_exists : Nonempty (SimpleCycle C.blockBoundary) := by
  have hne : C.blockBoundary.Nonempty := by
    by_contra hnot
    have he : C.blockBoundary = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnot
    have hpos := C.blockBoundary_area_positive
    simp [he] at hpos
  exact exists_simpleCycle C.blockBoundary_balanced hne

theorem blockBoundary_positive_cycle_exists :
    ∃ c : SimpleCycle C.blockBoundary,
      0 < ∑ i : Fin c.length,
        cross (C.centers (c.vertex i))
          (C.centers (c.vertex (finRotate c.length i))) :=
  exists_positive_weight_cycle C.blockBoundary
    (fun i j => cross (C.centers i) (C.centers j))
    C.blockBoundary_balanced C.blockBoundary_area_positive

def boundaryCycleOfBlock : SimpleCycle C.blockBoundary :=
  C.blockBoundary_positive_cycle_exists.choose

theorem boundaryCycleOfBlock_area_positive :
    0 < ∑ i : Fin C.boundaryCycleOfBlock.length,
      cross (C.centers (C.boundaryCycleOfBlock.vertex i))
        (C.centers (C.boundaryCycleOfBlock.vertex
          (finRotate C.boundaryCycleOfBlock.length i))) :=
  C.blockBoundary_positive_cycle_exists.choose_spec

theorem boundaryCycleOfBlock_length :
    3 ≤ C.boundaryCycleOfBlock.length ∧
      C.boundaryCycleOfBlock.length ≤ C.interfaceShell.card := by
  classical
  constructor
  · exact C.boundaryCycleOfBlock.length_ge_three C.blockBoundary_no_self
      C.blockBoundary_no_reverse
  · let S := Finset.univ.image C.boundaryCycleOfBlock.vertex
    have hcard : S.card = C.boundaryCycleOfBlock.length := by
      simp only [S, Finset.card_image_of_injective _ C.boundaryCycleOfBlock.vertex_injective,
        Finset.card_univ, Fintype.card_fin]
    have hsub : S ⊆ C.interfaceShell := by
      intro v hv
      obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp hv
      exact (C.blockBoundary_interface (C.boundaryCycleOfBlock.edge_mem i)).1
    have hle := Finset.card_le_card hsub
    omega

theorem boundaryCycleOfBlock_owner_faces (i : Fin C.boundaryCycleOfBlock.length) :
    ∃ f : C.Face, ∃ o : Fin C.siteCount,
      C.boundaryCycleOfBlock.vertex i ∈ f.val ∧
      C.boundaryCycleOfBlock.vertex (finRotate C.boundaryCycleOfBlock.length i)
        ∈ f.val ∧ o ∈ f.val ∧ o ∉ C.block ∧ o ∈ C.owners :=
  C.blockBoundary_external_face (C.boundaryCycleOfBlock.edge_mem i)

theorem boundaryCycleOfBlock_segments_no_cross
    (i j : Fin C.boundaryCycleOfBlock.length)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hcross :
      blend a (C.centers (C.boundaryCycleOfBlock.vertex i))
          (C.centers (C.boundaryCycleOfBlock.vertex
            (finRotate C.boundaryCycleOfBlock.length i))) =
      blend b (C.centers (C.boundaryCycleOfBlock.vertex j))
          (C.centers (C.boundaryCycleOfBlock.vertex
            (finRotate C.boundaryCycleOfBlock.length j)))) :
    i = j ∨ i = finRotate C.boundaryCycleOfBlock.length j ∨
      finRotate C.boundaryCycleOfBlock.length i = j := by
  have h := voronoiDualGraph_segment_intersection_shares_endpoint C.centers
    C.prepared.general_position.injective C.prepared.general_position.no_three
    C.prepared.general_position.no_four
    (C.blockBoundary_adjacent (C.boundaryCycleOfBlock.edge_mem i))
    (C.blockBoundary_adjacent (C.boundaryCycleOfBlock.edge_mem j))
    ha0 ha1 hb0 hb1 hcross
  rcases h with h | h | h | h
  · exact Or.inl (C.boundaryCycleOfBlock.vertex_injective h)
  · exact Or.inr (Or.inl (C.boundaryCycleOfBlock.vertex_injective h))
  · exact Or.inr (Or.inr (C.boundaryCycleOfBlock.vertex_injective h))
  · exact Or.inl ((finRotate C.boundaryCycleOfBlock.length).injective
      (C.boundaryCycleOfBlock.vertex_injective h))

end ActualCompetitor




end
end DiskCovering.N27.Lower.Classification
end

section
/-! The original block faces carry the same orientation and closed triangles
as the common Voronoi frontier theorem. -/

namespace DiskCovering.N27.Lower.Classification.ActualFaceGeometry
open DiskCovering.Geometry.Rod (orient)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Radial.RadialNormalization
open scoped Classical
noncomputable section

def Face.closedTriangle {m : ℕ} {centers : Fin m → Point} (f : Face centers) : Set Point :=
  DiskCovering.Geometry.Basic.PlaneTriangleTopology.triangle (centers (f.labels 0))
    (centers f.positiveSecond) (centers f.positiveThird)

def triangleUnion {m : ℕ} {centers : Fin m → Point}
    (faces : Finset (Face centers)) : Set Point :=
  {p | ∃ f ∈ faces, p ∈ f.closedTriangle}

private theorem positiveEdges_eq {m : ℕ} {centers : Fin m → Point} (f : Face centers) :
    f.positiveEdges = directedEdges (positiveTriangle f) := by
  have ho : f.originalOrientation = orient (centers (f.labels 0))
      (centers (f.labels 1)) (centers (f.labels 2)) := rfl
  unfold Face.positiveEdges Face.positiveSecond Face.positiveThird
    positiveTriangle directedEdges
  rw [ho]
  split_ifs <;> rfl

private theorem closedTriangle_eq {m : ℕ} {centers : Fin m → Point} (f : Face centers) :
    f.closedTriangle = DiskCovering.Geometry.Basic.VoronoiFaceFrontier.VoronoiFace.closedTriangle f := by
  have ho : f.originalOrientation = orient (centers (f.labels 0))
      (centers (f.labels 1)) (centers (f.labels 2)) := rfl
  unfold Face.closedTriangle Face.positiveSecond Face.positiveThird
    DiskCovering.Geometry.Basic.VoronoiFaceFrontier.VoronoiFace.closedTriangle positiveTriangle
  rw [ho]
  split_ifs <;> rfl

theorem triangleUnion_eq_common {m : ℕ} {centers : Fin m → Point}
    (faces : Finset (Face centers)) :
    triangleUnion faces = DiskCovering.Geometry.Basic.VoronoiFaceFrontier.triangleUnion faces := by
  simp only [triangleUnion, DiskCovering.Geometry.Basic.VoronoiFaceFrontier.triangleUnion, closedTriangle_eq]

theorem actualDirectedBoundary_eq_common {m : ℕ} {centers : Fin m → Point}
    (faces : Finset (Face centers)) :
    actualDirectedBoundary faces =
      DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges faces (fun f => directedEdges (positiveTriangle f)) := by
  ext e
  simp only [actualDirectedBoundary, actualDirectedEdges, DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges,
    DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.allEdges, Finset.mem_filter, Finset.mem_biUnion, positiveEdges_eq]

theorem triangleUnion_isCompact {m : ℕ} {centers : Fin m → Point} {r : ℝ}
    (h : NormalizedCover centers r) (hunit : ∀ i, inUnitDisk (centers i))
    (faces : Finset (Face centers)) : IsCompact (triangleUnion faces) := by
  rw [triangleUnion_eq_common]
  exact DiskCovering.Geometry.Basic.VoronoiFaceFrontier.triangleUnion_isCompact h hunit faces

theorem triangleUnion_frontier_subset_trace {m : ℕ} {centers : Fin m → Point} {r : ℝ}
    (h : NormalizedCover centers r) (hunit : ∀ i, inUnitDisk (centers i))
    (faces : Finset (Face centers)) :
    frontier (triangleUnion faces) ⊆
      DiskCovering.N27.Lower.Geometry.VoronoiFaceFrontier.edgeTrace centers (actualDirectedBoundary faces) := by
  rw [triangleUnion_eq_common, actualDirectedBoundary_eq_common]
  exact DiskCovering.N27.Lower.Geometry.VoronoiFaceFrontier.triangleUnion_frontier_subset_trace h hunit faces

end
end DiskCovering.N27.Lower.Classification.ActualFaceGeometry
end

section
/-!
# Exact semantic bridge for the four-cycle dual-cut test

A finite family of ORIGINAL faces, with every free edge on a specified
four-cycle, is entirely in that quadrilateral. Its non-cycle vertices
therefore number at most one. The proof uses the whole frontier and the
common diagonal kernel, not a supplied Jordan or dual-flooding assertion.
Disconnected face families are allowed. All count and cut premises are
finite combinatorial facts suitable for a pure certificate checker.
-/
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.Geometry.Basic (InTriangle blend cross vsub)
open DiskCovering.Geometry.Rod (orient orient_cyclic triangle_of_halfplanes)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry DiskCovering.Geometry.Circle.QuadrilateralRegion
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

/-- An uncancelled oriented edge has exactly one incident face in this
same family. The converse is unnecessary for the cut soundness theorem. -/
theorem boundary_pair_card_one (S : Finset C.Face)
    {e : Fin C.siteCount × Fin C.siteCount}
    (he : e∈actualDirectedBoundary S) :
    (S.filter (fun f => e.1∈f.val ∧ e.2∈f.val)).card=1 := by
  classical
  obtain ⟨f,hf,hfe⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
  have hne := (f.positive_edge_side C.prepared.general_position.no_three e hfe).1
  have hpair := (f.positive_edge_iff_pair e hne).mp (Or.inl hfe)
  have hsingle : S.filter (fun f => e.1∈f.val ∧ e.2∈f.val)={f} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨Finset.mem_filter.mpr ⟨hf,hpair⟩,?_⟩
    intro g hg
    rcases (ActualFaceGeometry.Face.positive_edge_iff_pair g e hne).mpr (Finset.mem_filter.mp hg).2 with hgpos | hgneg
    · exact positive_actual_edge_unique C.prepared.general_position.injective
        C.prepared.general_position.no_three C.prepared.general_position.no_four
        C.prepared.general_position.no_boundary_three g f e hgpos hfe
    · exact False.elim ((Finset.mem_filter.mp he).2
        (Finset.mem_biUnion.mpr ⟨g,(Finset.mem_filter.mp hg).1,hgneg⟩))
  rw [hsingle,Finset.card_singleton]

/-- Every free edge of S is one of the four actual boundary pairs. -/
def QuadCut (S : Finset C.Face) (i j k l : Fin C.siteCount) : Prop :=
  ∀a b : Fin C.siteCount, a≠b →
    (S.filter (fun f => a∈f.val ∧ b∈f.val)).card=1 → s(a,b)∈edges i j k l

/-- The computed cut has its TRUE bounded geometric side. A certificate
need not assert a winding number, convexity, or connected interior. -/
theorem quad_cut_enclosure (S : Finset C.Face) {i j k l : Fin C.siteCount}
    (habc : 0<orient (C.centers i) (C.centers j) (C.centers k))
    (hacd : 0<orient (C.centers i) (C.centers k) (C.centers l))
    (hcut : C.QuadCut S i j k l) :
    triangleUnion S⊆DiskCovering.Geometry.Circle.EmptyQuadrilateral.region
      (C.centers i) (C.centers j) (C.centers k) (C.centers l) := by
  apply DiskCovering.Geometry.CentralPatch.CompactStarEnclosure.subset_of_frontier_subset
    (triangleUnion_isCompact C.prepared.normalizedCover C.prepared.normalized S)
    (blend (1/2) (C.centers i) (C.centers k))
    (Or.inl (midpoint_both (C.centers i) (C.centers j) (C.centers k) (C.centers l)).1)
    (kernel habc hacd)
  intro p hp
  obtain ⟨e,he,t,ht,ht1,rfl⟩ := triangleUnion_frontier_subset_trace
    C.prepared.normalizedCover C.prepared.normalized S hp
  have hne := (actualDirectedBoundary_simple C.prepared.general_position.no_three S).1 e he
  have hedge := hcut e.1 e.2 hne (C.boundary_pair_card_one S he)
  have hmapped : s(C.centers e.1,C.centers e.2) ∈
      edges (C.centers i) (C.centers j) (C.centers k) (C.centers l) := by
    simp only [edges,Finset.mem_insert,Finset.mem_singleton] at hedge ⊢
    rcases hedge with h | h | h | h
    · exact Or.inl (congrArg (Sym2.map C.centers) h)
    · exact Or.inr (Or.inl (congrArg (Sym2.map C.centers) h))
    · exact Or.inr (Or.inr (Or.inl (congrArg (Sym2.map C.centers) h)))
    · exact Or.inr (Or.inr (Or.inr (congrArg (Sym2.map C.centers) h)))
  exact edge_mem_region hmapped ht ht1

def cutVertices (S : Finset C.Face) (i j k l : Fin C.siteCount) : Finset (Fin C.siteCount) :=
  S.biUnion (fun f => f.val) \ {i,j,k,l}

/-- A vertex of a certified bounded cut is a genuine geometric interior
site, not merely a label called `interior` by the generator. -/
theorem cutVertices_subset_interior (S : Finset C.Face) {i j k l : Fin C.siteCount}
    (hij : VoronoiAdjacent C.centers i j) (hjk : VoronoiAdjacent C.centers j k)
    (hkl : VoronoiAdjacent C.centers k l) (hli : VoronoiAdjacent C.centers l i)
    (hik : i≠k)
    (habc : 0<orient (C.centers i) (C.centers j) (C.centers k))
    (hacd : 0<orient (C.centers i) (C.centers k) (C.centers l))
    (hcut : C.QuadCut S i j k l) :
    C.cutVertices S i j k l⊆C.quadrilateralInterior i j k l := by
  classical
  intro z hz
  obtain ⟨hzS,hznot⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨f,hf,hzf⟩ := Finset.mem_biUnion.mp hzS
  have hneq : z≠i ∧ z≠j ∧ z≠k ∧ z≠l := by simpa using hznot
  have htri : C.centers z∈triangleUnion S := by
    have hh := ActualFaceGeometry.Face.positive_labels f
    have he := ActualFaceGeometry.Face.eq_three_members f hh.1 hh.2.2.1 hh.2.1
      hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2
    rw [he] at hzf
    simp only [Finset.mem_insert,Finset.mem_singleton] at hzf
    have harea := ActualFaceGeometry.Face.positive_orientation C.prepared.general_position.no_three f
    refine ⟨f,hf,?_⟩
    change InTriangle (C.centers (f.labels 0)) (C.centers (ActualFaceGeometry.Face.positiveSecond f))
      (C.centers (ActualFaceGeometry.Face.positiveThird f)) (C.centers z)
    rcases hzf with h | h | h <;> rw [h]
    · exact triangle_of_halfplanes harea (by simp [orient,cross,vsub])
        (by rw [← orient_cyclic]; exact harea.le) (by simp [orient,cross,vsub,mul_comm])
    · exact triangle_of_halfplanes harea (by simp [orient,cross,vsub,mul_comm])
        (by simp [orient,cross,vsub])
        (by rw [orient_cyclic]; exact harea.le)
    · exact triangle_of_halfplanes harea harea.le (by simp [orient,cross,vsub,mul_comm])
        (by simp [orient,cross,vsub])
  have hn := C.prepared.general_position.no_three
  exact C.mem_quadrilateralInterior.mpr
    (strict_of_region habc hacd (C.quad_cut_enclosure S habc hacd hcut htri)
      (hn i j z hij.1 hneq.2.1.symm hneq.1.symm)
      (hn j k z hjk.1 hneq.2.2.1.symm hneq.2.1.symm)
      (hn k l z hkl.1 hneq.2.2.2.symm hneq.2.2.1.symm)
      (hn l i z hli.1 hneq.1.symm hneq.2.2.2.symm)
      (hn i k z hik hneq.2.2.1.symm hneq.1.symm))

/-- The checker may use ANY finite face subfamily whose free edges are
among the four cycle edges; if it has two noncycle vertices, it is impossible. -/
theorem quad_cut_vertices_card_le_one (S : Finset C.Face) {i j k l : Fin C.siteCount}
    (hij : VoronoiAdjacent C.centers i j) (hjk : VoronoiAdjacent C.centers j k)
    (hkl : VoronoiAdjacent C.centers k l) (hli : VoronoiAdjacent C.centers l i)
    (hik : i≠k)
    (habc : 0<orient (C.centers i) (C.centers j) (C.centers k))
    (hacd : 0<orient (C.centers i) (C.centers k) (C.centers l))
    (hcut : C.QuadCut S i j k l) : (C.cutVertices S i j k l).card≤1 :=
  (Finset.card_le_card (C.cutVertices_subset_interior S hij hjk hkl hli hik
    habc hacd hcut)).trans
    (C.quadrilateral_interior_card_le_one hij hjk hkl hli habc hacd)

/-- Orientation-free version consumed by a finite four-cycle cut checker.
The set of cut vertices is unchanged by any cyclic shift or reversal. -/
theorem four_cycle_cut_card_le_one (S : Finset C.Face) {i j k l : Fin C.siteCount}
    (hij : VoronoiAdjacent C.centers i j) (hjk : VoronoiAdjacent C.centers j k)
    (hkl : VoronoiAdjacent C.centers k l) (hli : VoronoiAdjacent C.centers l i)
    (hik : i≠k) (hjl : j≠l) (hcut : C.QuadCut S i j k l) :
    (C.cutVertices S i j k l).card≤1 := by
  classical
  have hset1 : ({i,l,k,j} : Finset (Fin C.siteCount))={i,j,k,l} := by
    ext x; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
  have hset2 : ({j,k,l,i} : Finset (Fin C.siteCount))={i,j,k,l} := by
    ext x; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
  have hset3 : ({j,i,l,k} : Finset (Fin C.siteCount))={i,j,k,l} := by
    ext x; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
  rcases C.four_cycle_has_positive_frame hij hjk hkl hli hik hjl with h | h | h | h
  · exact C.quad_cut_vertices_card_le_one S hij hjk hkl hli hik h.1 h.2 hcut
  · have hcut' : C.QuadCut S i l k j := by
      simpa only [QuadCut,edges_reverse] using hcut
    have hh := C.quad_cut_vertices_card_le_one S
      (voronoiDualGraph_symmetric C.centers hli)
      (voronoiDualGraph_symmetric C.centers hkl)
      (voronoiDualGraph_symmetric C.centers hjk)
      (voronoiDualGraph_symmetric C.centers hij) hik h.1 h.2 hcut'
    simpa only [cutVertices,hset1] using hh
  · have hcut' : C.QuadCut S j k l i := by
      simpa only [QuadCut,edges_rotate] using hcut
    have hh := C.quad_cut_vertices_card_le_one S hjk hkl hli hij hjl h.1 h.2 hcut'
    simpa only [cutVertices,hset2] using hh
  · have he : edges j i l k=edges i j k l := by
      rw [edges_reverse j k l i,edges_rotate]
    have hcut' : C.QuadCut S j i l k := by
      simpa only [QuadCut,he] using hcut
    have hh := C.quad_cut_vertices_card_le_one S
      (voronoiDualGraph_symmetric C.centers hij)
      (voronoiDualGraph_symmetric C.centers hli)
      (voronoiDualGraph_symmetric C.centers hkl)
      (voronoiDualGraph_symmetric C.centers hjk) hjl h.1 h.2 hcut'
    simpa only [cutVertices,hset3] using hh

/-- A positive finite rejection certificate: two noncycle labels in the
same certified cut contradict global minimality of the actual cover. -/
theorem four_cycle_cut_excluded (S : Finset C.Face) {i j k l : Fin C.siteCount}
    (hij : VoronoiAdjacent C.centers i j) (hjk : VoronoiAdjacent C.centers j k)
    (hkl : VoronoiAdjacent C.centers k l) (hli : VoronoiAdjacent C.centers l i)
    (hik : i≠k) (hjl : j≠l) (hcut : C.QuadCut S i j k l)
    (hvertices : 2≤(C.cutVertices S i j k l).card) : False := by
  have h := C.four_cycle_cut_card_le_one S hij hjk hkl hli hik hjl hcut
  omega


end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

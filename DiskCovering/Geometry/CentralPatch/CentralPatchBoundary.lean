module

public import DiskCovering.Geometry.CentralPatch.CentralPatchRimCycle

@[expose] public section

/-!
Construct the complete central boundary on the original site labels.
Every rim edge has its real inside face, its real opposite outside face,
and an original unit-boundary supporter.  The simple cycle and its exact
block-shell image are conclusions of the preceding actual-geometry chain.
-/

namespace DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi Radial.RadialNormalization UnitDiskVoronoi.VoronoiInteriorLink UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
open FiniteComplex.FiniteBoundaryIntegral FiniteComplex.FiniteDirectedCycles
open scoped Classical
noncomputable section

theorem rim_outside_face {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c) {a b : Fin n}
    (he : (a, b) ∈ rim c (originalBlock root)) :
    ∃ g : VoronoiFace c, ∃ o : Fin n, o ∈ unitBoundaryCells c ∧
      g.val = {a, b, o} ∧ (b, a) ∈ directedEdges (positiveTriangle g) := by
  obtain ⟨haQ, hbQ, habAdj⟩ := rim_endpoints h he
  obtain ⟨f, hfQ, hfe⟩ := rim_inside_face he
  obtain ⟨_, _, haf, hbf, hab, _⟩ := directed_edge_owners h f hfe
  have haI := originalBlock_subset root haQ
  have hbI := originalBlock_subset root hbQ
  obtain ⟨g, hgf, hag, hbg⟩ := UnitDiskVoronoi.InteriorVoronoiDegree.interior_edge_second_face h
    (mem_interiorSites.mp haI) f haf hbf hab
  have hge : (b, a) ∈ directedEdges (positiveTriangle g) := by
    rcases (directed_or_swap_iff (siteGraph c) (positiveTriangle g)
      (positiveTriangle_valid h g) a b).mpr
      ⟨hab, by simpa only [positiveTriangle_vertices] using hag,
        by simpa only [positiveTriangle_vertices] using hbg⟩ with hg | hg
    · exact False.elim (hgf (directed_edge_unique h g f (a, b) hg hfe))
    · exact hg
  have hgnot : ¬ g.val ⊆ originalBlock root := by
    intro hgQ
    exact (Finset.mem_filter.mp he).2 (Finset.mem_biUnion.mpr
      ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgQ⟩, hge⟩)
  obtain ⟨o, hog, hoa, hob⟩ := face_exists_third_label g a b
  have hgval : g.val = {a, b, o} :=
    face_vertices_of_three h g hab hoa.symm hob.symm hag hbg hog
  have hoO : o ∈ unitBoundaryCells c := by
    by_contra ho
    have hoI : o ∈ interiorSites c := mem_interiorSites.mpr ho
    let va : InteriorVertex c := ⟨a, haI⟩
    let vb : InteriorVertex c := ⟨b, hbI⟩
    let vo : InteriorVertex c := ⟨o, hoI⟩
    have hva : va ∈ Combinatorics.RootBlock.block (adj c) root := (mem_originalBlock root va).mp haQ
    have hvb : vb ∈ Combinatorics.RootBlock.block (adj c) root := (mem_originalBlock root vb).mp hbQ
    have hvoa : adj c vo va := ⟨hoa, g.witness,
      g.witness_mem h.no_three_collinear _ hog,
      g.witness_mem h.no_three_collinear _ hag⟩
    have hvob : adj c vo vb := ⟨hob, g.witness,
      g.witness_mem h.no_three_collinear _ hog,
      g.witness_mem h.no_three_collinear _ hbg⟩
    have hvo := Combinatorics.RootBlock.mem_of_two_neighbors (adj c) (adj_symm c) hva hvb
      (fun hh => hab (congrArg Subtype.val hh)) hvoa hvob
    have hoQ : o ∈ originalBlock root := (mem_originalBlock root vo).mpr hvo
    apply hgnot
    rw [hgval]
    simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, haQ, hbQ, hoQ]
  exact ⟨g, o, hoO, hgval, hge⟩

theorem rim_cycle_vertex_image {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (hdeep : deepSites c ⊆ originalBlock root)
    (hcard : 3 ≤ (originalBlock root).card)
    (C : SimpleCycle (rim c (originalBlock root)))
    (hC : rim c (originalBlock root) = C.edges) :
    Finset.univ.image C.vertex = originalBlock root ∩ shellSites c := by
  ext v
  constructor
  · intro hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact (rim_shell_endpoints h root (C.edge_mem i)).1
  · intro hv
    obtain ⟨a, ha | ha⟩ := shell_incident_rim h root hroot hdeep hcard
      (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2
    · rw [hC] at ha
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg Prod.fst hi⟩
    · rw [hC] at ha
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image.mpr
        ⟨finRotate C.length i, Finset.mem_univ _, congrArg Prod.snd hi⟩

theorem exists_data {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (hdeep : deepSites c ⊆ originalBlock root)
    (hcard : 3 ≤ (originalBlock root).card) : Nonempty (Data c (originalBlock root)) := by
  obtain ⟨C, hC⟩ := exists_rim_cycle h root hroot hdeep hcard
  have hinside (i : Fin C.length) := rim_inside_face (C.edge_mem i)
  choose inside hinsideQ hinsideEdge using hinside
  have houtside (i : Fin C.length) := rim_outside_face h root (C.edge_mem i)
  choose outside supporter hsupporter houtsideVal houtsideEdge using houtside
  refine ⟨{
    size := C.length
    size_ge_three := C.length_ge_three (rim_no_self c (originalBlock root))
      (fun _ _ hh => rim_no_reverse hh)
    vertex := ⟨C.vertex, C.vertex_injective⟩
    vertex_image := rim_cycle_vertex_image h root hroot hdeep hcard C hC
    insideFace := inside
    outsideFace := outside
    inside_subset := hinsideQ
    inside_edge := hinsideEdge
    outside_edge := houtsideEdge
    support := supporter
    support_outer := hsupporter
    outside_vertices := houtsideVal
    rim_complete := hC }⟩

/-- The actual central boundary, with no supplied order, simple-boundary,
face table, supporter list, or winding premise. -/
def of_normalizedCover {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (hdeep : deepSites c ⊆ originalBlock root)
    (hcard : 3 ≤ (originalBlock root).card) : Data c (originalBlock root) :=
  Classical.choice (exists_data h root hroot hdeep hcard)


end
end DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

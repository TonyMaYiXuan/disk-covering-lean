module

public import DiskCovering.N21.Lower.Classification.InnerTopology

@[expose] public section

/-!
The middle vertex of a true consecutive inner ear has exactly its two
ear neighbors among the original interior sites.  Uniqueness of the two
rim incidences closes the two-vertex component of its inner link, and the
already proved real inner-link connectivity makes that component complete.
No ear-degree assumption is added to the geometric classification.
-/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (length)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiInteriorLink Geometry.CentralPatch.CentralPatchLink
open Geometry.CentralPatch.CentralPatchBoundary Geometry.CentralPatch.CentralPatchIncidence
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle

variable {R : ℝ} {D : StrictVoronoiCover R} (C : D.ActualAngularCycle)

/-- The complete III family has exactly one face on a selected rim edge;
both faces here retain their original labels. -/
theorem cycle_inside_face_unique (i : Fin C.cycle.length)
    (f g : D.Face) (hf : f∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D)) (hg : g∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D))
    (hif : C.cycle.vertex i∈f.val)
    (hnf : C.cycle.vertex (finRotate C.cycle.length i)∈f.val)
    (hig : C.cycle.vertex i∈g.val)
    (hng : C.cycle.vertex (finRotate C.cycle.length i)∈g.val) : f=g := by
  classical
  have he : (C.cycle.vertex i,C.cycle.vertex (finRotate C.cycle.length i))∈
      rim D.center D.interiorSites := by
    rw [←D.III_boundary_eq_rim]
    exact C.cycle.edge_mem i
  have hcard := pair_card_one_of_rim D.normalizedCover he
  have hfPair : f∈pairFaces D.center D.interiorSites
      (C.cycle.vertex i) (C.cycle.vertex (finRotate C.cycle.length i)) :=
    mem_pairFaces.mpr ⟨(D.mem_IIIfaces_iff_subset f).mp hf,hif,hnf⟩
  have hgPair : g∈pairFaces D.center D.interiorSites
      (C.cycle.vertex i) (C.cycle.vertex (finRotate C.cycle.length i)) :=
    mem_pairFaces.mpr ⟨(D.mem_IIIfaces_iff_subset g).mp hg,hig,hng⟩
  exact Finset.card_le_one.mp hcard.le _ hfPair _ hgPair

namespace ActualInnerEar

variable {C} (E : C.ActualInnerEar)

def leftSite : Fin D.m := C.cycle.vertex E.start
def middleSite : Fin D.m := C.cycle.vertex (finRotate C.cycle.length E.start)
def rightSite : Fin D.m :=
  C.cycle.vertex (finRotate C.cycle.length (finRotate C.cycle.length E.start))

theorem middle_inner : E.middleSite∈D.interiorSites :=
  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,C.vertex_is_interior _⟩

theorem left_inner : E.leftSite∈D.interiorSites :=
  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,C.vertex_is_interior _⟩

theorem right_inner : E.rightSite∈D.interiorSites :=
  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,C.vertex_is_interior _⟩

theorem left_adjacent : VoronoiAdjacent D.center E.middleSite E.leftSite :=
  (siteGraph D.center).adj_symm
    ((Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_actual_edge D) _ (C.cycle.edge_mem E.start))

theorem right_adjacent : VoronoiAdjacent D.center E.middleSite E.rightSite :=
  (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_actual_edge D) _
    (C.cycle.edge_mem (finRotate C.cycle.length E.start))

theorem left_support_inside : (C.support E.start).inside=E.face := by
  apply C.cycle_inside_face_unique E.start _ _
    (C.support E.start).insideIII E.faceIII
  · rw [(C.support E.start).inside_eq]; simp
  · rw [(C.support E.start).inside_eq]; simp
  · exact E.first_mem
  · exact E.second_mem

theorem right_support_inside :
    (C.support (finRotate C.cycle.length E.start)).inside=E.face := by
  apply C.cycle_inside_face_unique (finRotate C.cycle.length E.start) _ _
    (C.support (finRotate C.cycle.length E.start)).insideIII E.faceIII
  · rw [(C.support (finRotate C.cycle.length E.start)).inside_eq]; simp
  · rw [(C.support (finRotate C.cycle.length E.start)).inside_eq]; simp
  · exact E.second_mem
  · exact E.third_mem

/-- The genuine inner link cannot leave the two ear endpoints. -/
theorem inner_link_step {x y : Fin D.m}
    (hxy : (link D.center D.interiorSites E.middleSite).Adj x y)
    (hx : x=E.leftSite ∨ x=E.rightSite) :
    y=E.leftSite ∨ y=E.rightSite := by
  obtain ⟨hxyne,hxm,hym,f,hmf,hxf,hyf,hfI⟩ := hxy
  have hf : f∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D) := (D.mem_IIIfaces_iff_subset f).mpr hfI
  have hfe : f=E.face := by
    rcases hx with rfl | rfl
    · exact C.cycle_inside_face_unique E.start f E.face hf E.faceIII
        hxf hmf E.first_mem E.second_mem
    · exact C.cycle_inside_face_unique (finRotate C.cycle.length E.start)
        f E.face hf E.faceIII hmf hxf E.second_mem E.third_mem
  rw [hfe,E.face_eq] at hyf
  simp only [Finset.mem_insert,Finset.mem_singleton] at hyf
  rcases hyf with hy | hy | hy
  · exact Or.inl hy
  · exact False.elim (hym hy)
  · exact Or.inr hy

/-- This is a statement about every actual interior neighbor of the
physical middle center, not only about the selected certificate edges. -/
theorem inner_neighbor_iff (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14) (v : Fin D.m) :
    (v∈D.interiorSites ∧ VoronoiAdjacent D.center E.middleSite v) ↔
      v=E.leftSite ∨ v=E.rightSite := by
  constructor
  · rintro ⟨hvI,hmv⟩
    obtain ⟨hsize,⟨S⟩⟩ := C.inner_skeleton_exists hR hB
    obtain ⟨p⟩ := S.inner_link_reachable hsize E.middle_inner E.left_inner hvI
      E.left_adjacent hmv
    have along : ∀ {x y : Fin D.m},
        (link D.center D.interiorSites E.middleSite).Walk x y →
        (x=E.leftSite ∨ x=E.rightSite) → y=E.leftSite ∨ y=E.rightSite := by
      intro x y q
      induction q with
      | nil => exact id
      | cons h q ih => exact fun hx=>ih (E.inner_link_step h hx)
    exact along p (Or.inl rfl)
  · rintro (rfl | rfl)
    · exact ⟨E.left_inner,E.left_adjacent⟩
    · exact ⟨E.right_inner,E.right_adjacent⟩

open scoped Classical in
theorem interior_neighbors_eq (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14) :
    D.interiorSites.filter (fun v=>VoronoiAdjacent D.center E.middleSite v)=
      {E.leftSite,E.rightSite} := by
  classical
  ext v
  simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
  exact E.inner_neighbor_iff hR hB v

end ActualInnerEar
end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N21.Lower.Classification

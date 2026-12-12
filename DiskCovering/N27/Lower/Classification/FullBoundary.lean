module

public import DiskCovering.N27.Lower.Classification.Bundle05

@[expose] public section

/-!
The selected simple cycle is the complete original block boundary.

Both inclusions in the actual face filling are proved.  A common edge of
two block faces cannot be a selected boundary edge, since its known outer
face contains a true owner.  Coefficients therefore propagate through the
now-proved connected block face graph.  The full oriented boundary follows
from the original F₂ edge equations, retaining its actual orientation.
-/

namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (C : ActualCompetitor R)

theorem owner_face_not_blockFaces (f : C.Face) {o : Fin C.siteCount}
    (ho : o ∈ C.owners) (hof : o ∈ f.val) : f ∉ C.blockFaces := by
  intro hf
  exact (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp
    (C.block_subset_nonowners ((C.mem_blockFaces f).mp hf hof))) ho

theorem blockCycleEdge_injective : Function.Injective C.blockCycleEdge := by
  intro i j hij
  have hp := congrArg Subtype.val hij
  change s(C.boundaryCycleOfBlock.vertex i,
      C.boundaryCycleOfBlock.vertex (finRotate C.boundaryCycleOfBlock.length i)) =
    s(C.boundaryCycleOfBlock.vertex j,
      C.boundaryCycleOfBlock.vertex (finRotate C.boundaryCycleOfBlock.length j)) at hp
  rcases Sym2.eq_iff.mp hp with ⟨hi,_⟩ | ⟨hi,hj⟩
  · exact C.boundaryCycleOfBlock.vertex_injective hi
  · have hback : (C.boundaryCycleOfBlock.vertex
        (finRotate C.boundaryCycleOfBlock.length j),
        C.boundaryCycleOfBlock.vertex j) ∈ C.blockBoundary := by
      simpa only [hi,hj] using C.boundaryCycleOfBlock.edge_mem i
    exact False.elim (C.blockBoundary_no_reverse _ _
      (C.boundaryCycleOfBlock.edge_mem j) hback)

theorem blockCycleChain_on_edge (i : Fin C.boundaryCycleOfBlock.length) :
    C.blockCycleChain (C.blockCycleEdge i) = 1 := by
  unfold blockCycleChain
  have heq (j : Fin C.boundaryCycleOfBlock.length) :
      C.blockCycleEdge j = C.blockCycleEdge i ↔ j = i := C.blockCycleEdge_injective.eq_iff
  simp only [heq]
  simp

theorem cycleEdge_one_blockFace (i : Fin C.boundaryCycleOfBlock.length)
    (f g : C.Face) (hf : f ∈ C.blockFaces) (hg : g ∈ C.blockFaces)
    (hfe : (C.blockCycleEdge i).val ∈ f.linkTriangle.edges)
    (hge : (C.blockCycleEdge i).val ∈ g.linkTriangle.edges) : f = g := by
  by_contra hfg
  obtain ⟨h,o,hah,hbh,hoh,_hoout,ho⟩ :=
    C.blockBoundary_external_face (C.boundaryCycleOfBlock.edge_mem i)
  have hne := (C.blockBoundary_adjacent (C.boundaryCycleOfBlock.edge_mem i)).1
  have hhe : (C.blockCycleEdge i).val ∈ h.linkTriangle.edges :=
    (h.linkTriangle_edge _ _).mpr ⟨hne,hah,hbh⟩
  have hpair := C.actualEdge_faces_eq_pair (C.blockCycleEdge i) f g hfg hfe hge
  have hmem : h ∈ ({f,g} : Finset C.Face) := by
    rw [← hpair]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hhe⟩
  have hn := C.owner_face_not_blockFaces h ho hoh
  simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl <;> contradiction

/-- Across two actual block faces the selected-cycle value is zero. -/
theorem blockFaces_shared_edge_chain_zero (e : ActualEdge C.centers)
    (f g : C.Face) (hf : f ∈ C.blockFaces) (hg : g ∈ C.blockFaces) (hfg : f ≠ g)
    (hfe : e.val ∈ f.linkTriangle.edges) (hge : e.val ∈ g.linkTriangle.edges) :
    C.blockCycleChain e = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have hne : C.blockCycleEdge i ≠ e := by
    intro hi
    exact hfg (C.cycleEdge_one_blockFace i f g hf hg
      (by simpa only [hi] using hfe) (by simpa only [hi] using hge))
  simp only [hne,ite_false]

theorem blockFillingCoeff_eq_on_blockFaces (f g : ↥C.blockFaces) :
    C.blockFillingCoeff f.val = C.blockFillingCoeff g.val := by
  have hstep {a b : ↥C.blockFaces} (hab : C.blockFaceGraph.Adj a b) :
      C.blockFillingCoeff a.val = C.blockFillingCoeff b.val := by
    obtain ⟨hne,pair,ha,hb⟩ := hab
    have hne' : a.val ≠ b.val := fun h => hne (Subtype.ext h)
    have hedge : pair ∈ (actualLinkSkeleton C.centers).edgeSet :=
      (a.val.linkTriangle.valid_iff_edges_subset (actualLinkSkeleton C.centers)).mp
        (a.val.linkTriangle_valid C.prepared.general_position.no_three) pair ha
    let e : ActualEdge C.centers := ⟨pair,hedge⟩
    exact C.blockFilling_eq_of_shared_zero_edge e a.val b.val ha hb
      (C.blockFaces_shared_edge_chain_zero e a.val b.val a.property b.property hne' ha hb)
  obtain ⟨walk⟩ := C.blockFaceGraph_connected.preconnected f g
  induction walk with
  | nil => rfl
  | cons h p ih => exact (hstep h).trans ih

theorem blockFillingFaces_nonempty : C.blockFillingFaces.Nonempty := by
  by_contra hn
  have hz : ∀ f : C.Face, C.blockFillingCoeff f = 0 := by
    intro f
    by_contra h
    exact hn ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  let i : Fin C.boundaryCycleOfBlock.length := ⟨0,C.boundaryCycleOfBlock.length_pos⟩
  have he := C.blockFilling_edge_equation (C.blockCycleEdge i)
  have hsum : (∑ f ∈ Finset.univ.filter
      (fun f : C.Face => (C.blockCycleEdge i).val ∈ f.linkTriangle.edges),
      C.blockFillingCoeff f) = 0 := by
    exact Finset.sum_eq_zero (fun f _ => hz f)
  rw [hsum,C.blockCycleChain_on_edge i] at he
  exact zero_ne_one he

theorem blockFillingCoeff_one_on_blockFaces (f : C.Face) (hf : f ∈ C.blockFaces) :
    C.blockFillingCoeff f = 1 := by
  obtain ⟨g,hg⟩ := C.blockFillingFaces_nonempty
  have hgB := C.blockFillingFaces_subset_blockFaces hg
  have he := C.blockFillingCoeff_eq_on_blockFaces ⟨f,hf⟩ ⟨g,hgB⟩
  have hall : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hall (C.blockFillingCoeff g) with hz | hone
  · exact False.elim ((Finset.mem_filter.mp hg).2 hz)
  · exact he.trans hone

/-- All and only the original block faces fill the selected cycle. -/
theorem blockFillingFaces_eq_blockFaces : C.blockFillingFaces = C.blockFaces := by
  apply Finset.Subset.antisymm C.blockFillingFaces_subset_blockFaces
  intro f hf
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rw [C.blockFillingCoeff_one_on_blockFaces f hf]
  exact one_ne_zero

theorem blockBoundary_chain_one {a b : Fin C.siteCount}
    (hab : (a,b) ∈ C.blockBoundary) :
    C.blockCycleChain (C.actualPairEdge a b (C.blockBoundary_adjacent hab)) = 1 := by
  obtain ⟨hne,_ha,_hb,f,hf,hfe⟩ := C.blockBoundary_internal_face hab
  have hfp := (f.positive_edge_iff_pair (a,b) hne).mp (Or.inl hfe)
  obtain ⟨g,o,hag,hbg,hog,_hoout,ho⟩ := C.blockBoundary_external_face hab
  have hfg : f ≠ g := by
    intro he
    exact C.owner_face_not_blockFaces g ho hog (he ▸ hf)
  let e := C.actualPairEdge a b (C.blockBoundary_adjacent hab)
  have hfaces := C.actualEdge_faces_eq_pair e f g hfg
    ((f.linkTriangle_edge a b).mpr ⟨hne,hfp⟩)
    ((g.linkTriangle_edge a b).mpr ⟨hne,hag,hbg⟩)
  have he := C.blockFilling_edge_equation e
  rw [hfaces] at he
  have hfi := C.blockFillingCoeff_one_on_blockFaces f hf
  have hgz := C.blockFilling_zero_of_owner g ho hog
  simpa [hfg,hfi,hgz] using he.symm

/-- The one selected simple directed cycle is the entire uncanceled
boundary of the complete original central block. -/
theorem blockBoundary_eq_cycle_edges : C.blockBoundary = C.boundaryCycleOfBlock.edges := by
  apply Finset.Subset.antisymm
  · rintro ⟨a,b⟩ hab
    let e := C.actualPairEdge a b (C.blockBoundary_adjacent hab)
    have hone := C.blockBoundary_chain_one hab
    have hex : ∃ i, C.blockCycleEdge i = e := by
      by_contra! hn
      have hz : C.blockCycleChain e = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        simp only [hn i,ite_false]
      exact zero_ne_one (hz.symm.trans hone)
    obtain ⟨i,hi⟩ := hex
    have hp := congrArg Subtype.val hi
    change s(C.boundaryCycleOfBlock.vertex i,
      C.boundaryCycleOfBlock.vertex (finRotate C.boundaryCycleOfBlock.length i)) = s(a,b) at hp
    rcases Sym2.eq_iff.mp hp with ⟨hia,hib⟩ | ⟨hib,hia⟩
    · apply Finset.mem_image.mpr
      exact ⟨i,Finset.mem_univ _,Prod.ext hia hib⟩
    · have hback : (b,a) ∈ C.blockBoundary := by
        simpa only [hib,hia] using C.boundaryCycleOfBlock.edge_mem i
      exact False.elim (C.blockBoundary_no_reverse a b hab hback)
  · exact C.boundaryCycleOfBlock.edges_subset



end
end DiskCovering.N27.Lower.Classification.ActualCompetitor

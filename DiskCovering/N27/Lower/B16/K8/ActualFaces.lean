module

public import DiskCovering.N27.Lower.B16.K8.DeepColors
meta import DiskCovering.N27.Lower.B16.K8.DeepColors
public import DiskCovering.N27.Lower.Classification.Bundle04
meta import DiskCovering.N27.Lower.Classification.Bundle04

@[expose] public section


/-! The actual balanced diagram has precisely the 16 owner, 8 shell and
3 deep sites. Its one bijection transports the complete actual face atlas.
Owner chords are still allowed at this point. -/
namespace DiskCovering.N27.Lower.B16.K8.Classification
open DiskCovering.N27.Lower.Classification (ActualCompetitor ActualFaceAtlas)
open Elimination.Residual DiskCovering.N27.Lower.Residual DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceRealization
open DiskCovering.N27.Lower.Classification.BoundarySourceRealization (FaceRealized FacesRealized face_of_actual face_of_pair)
open scoped Classical
noncomputable section
set_option maxHeartbeats 0

namespace ColoredEightDiagram
variable {R : ℝ} {C : ActualCompetitor R} (E : ColoredEightDiagram C)

@[simp] theorem vertex_owner (i : Fin 16) : E.vertex (ownerLabel i)=E.base.owner i :=
  E.base.vertex_owner E.deep i
@[simp] theorem vertex_shell (i : Fin 8) : E.vertex (shellLabel i)=E.base.shell i :=
  E.base.vertex_shell E.deep i
@[simp] theorem vertex_deep (i : Fin 3) : E.vertex (deepLabel i)=E.deep i :=
  E.base.vertex_deep E.deep i

theorem deep_nonowner (i : Fin 3) : E.deep i∉C.owners :=
  DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp
    (C.block_subset_nonowners (Finset.mem_sdiff.mp (E.deep_mem i)).1)

theorem owner_ne_deep (i : Fin 16) (j : Fin 3) : E.base.owner i≠E.deep j := by
  intro h
  exact E.deep_nonowner j (h ▸ E.base.owner_mem i)

theorem shell_ne_deep (i : Fin 8) (j : Fin 3) : E.base.shell i≠E.deep j := by
  intro h
  have hs := (Finset.mem_inter.mp (E.base.shell_mem i)).2
  exact (Finset.mem_sdiff.mp (E.deep_mem j)).2 (h ▸ hs)

theorem no_owner_deep (i : Fin 16) (j : Fin 3) :
    ¬ VoronoiAdjacent C.centers (E.base.owner i) (E.deep j) := by
  intro h
  apply (Finset.mem_sdiff.mp (E.deep_mem j)).2
  exact Finset.mem_filter.mpr ⟨C.block_subset_nonowners
    (Finset.mem_sdiff.mp (E.deep_mem j)).1,E.base.owner i,E.base.owner_mem i,
    voronoiDualGraph_symmetric C.centers h⟩

theorem deep_surjective (E : ColoredEightDiagram C) {v : Fin C.siteCount} (hv : v∈C.blockDeep) :
    ∃ j : Fin 3, E.deep j=v := by
  obtain ⟨j,hj⟩ := (colorPerm_bijective E.permutation).2 (E.base.palette ⟨v,hv⟩)
  refine ⟨j,?_⟩
  simp only [deep,hj,E.base.deepForPalette_palette]

theorem label_cases (v : Fin 27) :
    (∃ i : Fin 16, v=ownerLabel i) ∨ (∃ j : Fin 8, v=shellLabel j) ∨
      (∃ d : Fin 3, v=deepLabel d) := by
  have h : ∀ v : Fin 27,
    (∃ i : Fin 16, v=ownerLabel i) ∨ (∃ j : Fin 8, v=shellLabel j) ∨
      (∃ d : Fin 3, v=deepLabel d) := by native_decide
  exact h v

theorem vertex_injective : Function.Injective E.vertex := by
  intro a b hab
  rcases label_cases a with ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩ <;>
    rcases label_cases b with ⟨b,rfl⟩ | ⟨b,rfl⟩ | ⟨b,rfl⟩ <;>
    simp only [E.vertex_owner,E.vertex_shell,E.vertex_deep] at hab
  · exact congrArg ownerLabel (E.base.owner_injective hab)
  · exact False.elim (E.base.owner_ne_shell a b hab)
  · exact False.elim (E.owner_ne_deep a b hab)
  · exact False.elim (E.base.owner_ne_shell b a hab.symm)
  · exact congrArg shellLabel (E.base.shell_injective hab)
  · exact False.elim (E.shell_ne_deep a b hab)
  · exact False.elim (E.owner_ne_deep b a hab.symm)
  · exact False.elim (E.shell_ne_deep b a hab.symm)
  · exact congrArg deepLabel (E.deep_injective hab)

theorem vertex_surjective : Function.Surjective E.vertex := by
  intro v
  by_cases ho : v∈C.owners
  · obtain ⟨i,rfl⟩ := E.base.owner_surjective ho
    exact ⟨ownerLabel i,E.vertex_owner i⟩
  have hi : v∈C.nonowners := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr ho
  have hb : v∈C.block := by
    by_contra hh
    have hm : v∈C.outsideBlock := Finset.mem_sdiff.mpr ⟨hi,hh⟩
    rw [E.base.outside_empty] at hm
    exact Finset.notMem_empty _ hm
  by_cases hs : v∈shellSites C.centers
  · obtain ⟨j,rfl⟩ := E.base.shell_surjective (Finset.mem_inter.mpr ⟨hb,hs⟩)
    exact ⟨shellLabel j,E.vertex_shell j⟩
  · obtain ⟨j,rfl⟩ := E.deep_surjective (Finset.mem_sdiff.mpr ⟨hb,hs⟩)
    exact ⟨deepLabel j,E.vertex_deep j⟩

def atlas : ActualFaceAtlas C 27 :=
  ⟨E.vertex,⟨E.vertex_injective,E.vertex_surjective⟩⟩
abbrev normalizedFace := E.atlas.normalizedFace
abbrev actualFaces := E.atlas.actualFaces
abbrev incidence := @DiskCovering.N27.Lower.Classification.ActualFaceAtlas.incidence 27

@[simp] theorem mem_normalizedFace (f : C.Face) (a : Fin 27) :
    a∈E.normalizedFace f ↔ E.vertex a∈f.val := E.atlas.mem_normalizedFace f a

theorem actualFace_exists {f : Finset (Fin 27)} (hf : f∈E.actualFaces) :
    ∃ g : C.Face,g.val=f.image E.vertex := E.atlas.actualFace_exists hf

theorem actualFaces_card_three {f : Finset (Fin 27)} (hf : f∈E.actualFaces) : f.card=3 :=
  E.atlas.actualFaces_card_three hf

theorem actualFaces_pair {f : Finset (Fin 27)} (hf : f∈E.actualFaces)
    {a b : Fin 27} (ha : a∈f) (hb : b∈f) (hne : a≠b) :
    VoronoiAdjacent C.centers (E.vertex a) (E.vertex b) := E.atlas.actualFaces_pair hf ha hb hne

theorem normalizedFace_triangle (f : C.Face) (a b c : Fin 27)
    (hf : f.val={E.vertex a,E.vertex b,E.vertex c}) :
    E.normalizedFace f={a,b,c} := E.atlas.normalizedFace_triangle f a b c hf

theorem actualFaces_triangle {a b c : Fin 27}
    (hab : VoronoiAdjacent C.centers (E.vertex a) (E.vertex b))
    (hbc : VoronoiAdjacent C.centers (E.vertex b) (E.vertex c))
    (hca : VoronoiAdjacent C.centers (E.vertex c) (E.vertex a)) :
    ({a,b,c} : Finset (Fin 27))∈E.actualFaces := E.atlas.actualFaces_triangle hab hbc hca

theorem incidence_zero_or_two (a b : Fin 27) (hne : a≠b) (ha : E.vertex a∉C.owners) :
    incidence E.actualFaces a b=0 ∨ incidence E.actualFaces a b=2 :=
  E.atlas.incidence_zero_or_two a b hne ha

theorem actualFaces_pos_incidence_adj (a b : Fin 27) (hne : a≠b)
    (h : 0 < incidence E.actualFaces a b) :
    VoronoiAdjacent C.centers (E.vertex a) (E.vertex b) :=
  E.atlas.actualFaces_pos_incidence_adj a b hne h

theorem shell_edge_faces (j : Fin 8) (f : C.Face)
    (ha : E.base.shell j∈f.val) (hb : E.base.shell (next j)∈f.val) :
    f=E.base.outerFace j ∨ f=E.base.innerFace j := by
  have hne : E.base.shell j≠E.base.shell (next j) :=
    fun h => E.base.next_ne j (E.base.shell_injective h)
  have ho : E.base.shell j∈(E.base.outerFace j).val ∧
      E.base.shell (next j)∈(E.base.outerFace j).val := by rw [E.base.outer_labels]; simp
  have hi := E.base.inner_members j
  have hdiff : E.base.outerFace j≠E.base.innerFace j := by
    intro he
    have hm : E.base.owner (DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData.support j)∈
        (E.base.innerFace j).val := by rw [← he,E.base.outer_labels]; simp
    exact (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp
      (C.block_subset_nonowners (E.base.inner_subset j hm))) (E.base.owner_mem _)
  let e := C.actualPairEdge (E.base.shell j) (E.base.shell (next j))
    (C.face_adjacency f ha hb hne)
  have he := C.actualEdge_faces_eq_pair e (E.base.outerFace j) (E.base.innerFace j) hdiff
    (((E.base.outerFace j).linkTriangle_edge _ _).mpr ⟨hne,ho⟩)
    (((E.base.innerFace j).linkTriangle_edge _ _).mpr ⟨hne,hi⟩)
  have hm : f∈({E.base.outerFace j,E.base.innerFace j} : Finset C.Face) := by
    rw [← he]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(f.linkTriangle_edge _ _).mpr ⟨hne,ha,hb⟩⟩
  simpa using hm


end ColoredEightDiagram
end
end DiskCovering.N27.Lower.B16.K8.Classification

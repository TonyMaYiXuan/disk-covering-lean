module

public import DiskCovering.N27.Lower.B15.OuterEars
meta import DiskCovering.N27.Lower.B15.OuterEars

@[expose] public section


/-! The same 27 physical labels give a bijection with the actual sites.
This file transports the complete actual face family and its incidence
counts through that bijection.  No abstract triangulation is supplied. -/
namespace DiskCovering.N27.Lower.B15.Classification
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.N27.Lower.Residual DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open DiskCovering.N27.Lower.B15.Classification.B15LayerData DiskCovering.N27.Lower.B15.Classification.B15SourceRealization
open scoped Classical
noncomputable section
set_option maxHeartbeats 0

namespace ColoredNineShellDiagram
variable {R : ℝ} {C : ActualCompetitor R} (E : ColoredNineShellDiagram C)

@[simp] theorem vertex_owner (i : Fin 15) : E.vertex (ownerLabel i)=E.base.owner i :=
  E.base.vertex_owner E.deep i
@[simp] theorem vertex_shell (i : Fin 9) : E.vertex (shellLabel i)=E.base.shell i :=
  E.base.vertex_shell E.deep i
@[simp] theorem vertex_deep (i : Fin 3) : E.vertex (deepLabel i)=E.deep i :=
  E.base.vertex_deep E.deep i

theorem deep_nonowner (i : Fin 3) : E.deep i∉C.owners :=
  DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp
    (C.block_subset_nonowners (Finset.mem_sdiff.mp (E.deep_mem i)).1)

theorem owner_ne_deep (i : Fin 15) (j : Fin 3) : E.base.owner i≠E.deep j := by
  intro h
  exact E.deep_nonowner j (h ▸ E.base.owner_mem i)

theorem shell_ne_deep (i : Fin 9) (j : Fin 3) : E.base.shell i≠E.deep j := by
  intro h
  have hs := (Finset.mem_inter.mp (E.base.shell_mem i)).2
  exact (Finset.mem_sdiff.mp (E.deep_mem j)).2 (h ▸ hs)

theorem no_owner_deep (i : Fin 15) (j : Fin 3) :
    ¬ VoronoiAdjacent C.centers (E.base.owner i) (E.deep j) := by
  intro h
  apply (Finset.mem_sdiff.mp (E.deep_mem j)).2
  exact Finset.mem_filter.mpr ⟨C.block_subset_nonowners
    (Finset.mem_sdiff.mp (E.deep_mem j)).1,E.base.owner i,E.base.owner_mem i,
    voronoiDualGraph_symmetric C.centers h⟩

theorem deep_surjective (E : ColoredNineShellDiagram C) {v : Fin C.siteCount} (hv : v∈C.blockDeep) :
    ∃ j : Fin 3, E.deep j=v := by
  obtain ⟨j,hj⟩ := (colorPerm_bijective E.permutation).2 (E.base.palette ⟨v,hv⟩)
  refine ⟨j,?_⟩
  simp only [deep,hj,E.base.deepForPalette_palette]

theorem label_cases (v : Fin 27) :
    (∃ i : Fin 15, v=ownerLabel i) ∨ (∃ j : Fin 9, v=shellLabel j) ∨
      (∃ d : Fin 3, v=deepLabel d) := by
  have h : ∀ v : Fin 27,
    (∃ i : Fin 15, v=ownerLabel i) ∨ (∃ j : Fin 9, v=shellLabel j) ∨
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

def siteEquiv : Fin 27 ≃ Fin C.siteCount :=
  Equiv.ofBijective E.vertex ⟨E.vertex_injective,E.vertex_surjective⟩

def normalizedFace (f : C.Face) : Finset (Fin 27) :=
  Finset.univ.filter (fun a => E.vertex a∈f.val)

@[simp] theorem mem_normalizedFace (f : C.Face) (a : Fin 27) :
    a∈E.normalizedFace f ↔ E.vertex a∈f.val := by simp [normalizedFace]

theorem normalizedFace_image (f : C.Face) :
    E.normalizedFace f=f.val.image E.siteEquiv.symm := by
  ext a
  constructor
  · intro ha
    exact Finset.mem_image.mpr ⟨E.vertex a,(E.mem_normalizedFace f a).mp ha,
      E.siteEquiv.symm_apply_apply a⟩
  · rintro ha
    obtain ⟨v,hv,hva⟩ := Finset.mem_image.mp ha
    subst a
    apply (E.mem_normalizedFace f _).mpr
    change E.siteEquiv (E.siteEquiv.symm v)∈f.val
    simpa only [Equiv.apply_symm_apply] using hv

theorem normalizedFace_card (f : C.Face) : (E.normalizedFace f).card=3 := by
  rw [E.normalizedFace_image,Finset.card_image_of_injective _ E.siteEquiv.symm.injective]
  exact f.card

theorem normalizedFace_injective : Function.Injective E.normalizedFace := by
  intro f g hfg
  apply Subtype.ext
  ext v
  obtain ⟨a,rfl⟩ := E.vertex_surjective v
  rw [← E.mem_normalizedFace,← E.mem_normalizedFace,hfg]

def actualFaces : Finset (Finset (Fin 27)) := Finset.univ.image E.normalizedFace

theorem image_vertex_normalized (f : C.Face) : (E.normalizedFace f).image E.vertex=f.val := by
  ext v
  constructor
  · intro hv
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
    exact (E.mem_normalizedFace f a).mp ha
  · intro hv
    obtain ⟨a,rfl⟩ := E.vertex_surjective v
    exact Finset.mem_image.mpr ⟨a,(E.mem_normalizedFace f a).mpr hv,rfl⟩

theorem actualFace_exists {f : Finset (Fin 27)} (hf : f∈E.actualFaces) :
    ∃ g : C.Face, g.val=f.image E.vertex := by
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hf
  exact ⟨g,(E.image_vertex_normalized g).symm⟩

theorem actualFaces_card_three {f : Finset (Fin 27)} (hf : f∈E.actualFaces) : f.card=3 := by
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hf
  exact E.normalizedFace_card g

theorem actualFaces_pair {f : Finset (Fin 27)} (hf : f∈E.actualFaces)
    {a b : Fin 27} (ha : a∈f) (hb : b∈f) (hne : a≠b) :
    VoronoiAdjacent C.centers (E.vertex a) (E.vertex b) := by
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hf
  exact C.face_adjacency g ((E.mem_normalizedFace g a).mp ha)
    ((E.mem_normalizedFace g b).mp hb) (fun h => hne (E.vertex_injective h))

theorem normalizedFace_triangle (f : C.Face) (a b c : Fin 27)
    (hf : f.val={E.vertex a,E.vertex b,E.vertex c}) :
    E.normalizedFace f={a,b,c} := by
  ext v
  simp only [E.mem_normalizedFace,hf,Finset.mem_insert,Finset.mem_singleton,
    E.vertex_injective.eq_iff]

theorem actualFaces_triangle {a b c : Fin 27}
    (hab : VoronoiAdjacent C.centers (E.vertex a) (E.vertex b))
    (hbc : VoronoiAdjacent C.centers (E.vertex b) (E.vertex c))
    (hca : VoronoiAdjacent C.centers (E.vertex c) (E.vertex a)) :
    ({a,b,c} : Finset (Fin 27))∈E.actualFaces := by
  obtain ⟨f,hf⟩ := C.clique_has_actual_face hab hbc hca
  exact Finset.mem_image.mpr ⟨f,Finset.mem_univ _,E.normalizedFace_triangle f a b c hf⟩

def incidence (F : Finset (Finset (Fin 27))) (a b : Fin 27) : ℕ :=
  (F.filter (fun f => a∈f ∧ b∈f)).card

theorem incidence_comm (F : Finset (Finset (Fin 27))) (a b : Fin 27) :
    incidence F a b=incidence F b a := by
  unfold incidence
  congr 1
  ext f
  simp only [Finset.mem_filter,and_comm]

theorem incidence_transport (a b : Fin 27) (hne : a≠b) :
    incidence E.actualFaces a b=
      (Finset.univ.filter (fun f : C.Face =>
        s(E.vertex a,E.vertex b)∈f.linkTriangle.edges)).card := by
  unfold incidence actualFaces
  rw [Finset.filter_image,Finset.card_image_of_injective _ E.normalizedFace_injective]
  apply congrArg Finset.card
  ext f
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,E.mem_normalizedFace,
    DiskCovering.N27.Lower.Classification.ActualFaceGeometry.Face.linkTriangle_edge]
  exact ⟨fun h => ⟨fun he => hne (E.vertex_injective he),h⟩,fun h => h.2⟩

theorem not_boundary_of_nonowner {a b : Fin C.siteCount} (ha : a∉C.owners) :
    ({a,b} : Finset (Fin C.siteCount))∉C.ownerBoundaryPairs := by
  intro h
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
  have hm : a∈({C.ownerCycle.owner i,C.ownerCycle.owner (C.ownerCycle.next i)} :
      Finset (Fin C.siteCount)) := by
    change a ∈ (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C.ownerCycle) i
    rw [hi]
    simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl | rfl
  · exact ha ((C.ownerCycle_exact _).mpr ⟨i,rfl⟩)
  · exact ha ((C.ownerCycle_exact _).mpr ⟨C.ownerCycle.next i,rfl⟩)

theorem incidence_zero_or_two (a b : Fin 27) (hne : a≠b)
    (ha : E.vertex a∉C.owners) :
    incidence E.actualFaces a b=0 ∨ incidence E.actualFaces a b=2 := by
  by_cases he : VoronoiAdjacent C.centers (E.vertex a) (E.vertex b)
  · right
    rw [E.incidence_transport a b hne,C.actualLink_pair_incidence _ _ he,
      ite_eq_right (not_boundary_of_nonowner (C:=C) ha)]
  · left
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    have h := Finset.mem_filter.mp hf
    exact he (E.actualFaces_pair h.1 h.2.1 h.2.2 hne)

theorem shell_edge_faces (j : Fin 9) (f : C.Face)
    (ha : E.base.shell j∈f.val) (hb : E.base.shell (next j)∈f.val) :
    f=E.base.outerFace j ∨ f=E.base.innerFace j := by
  have hne : E.base.shell j≠E.base.shell (next j) :=
    fun h => E.base.next_ne j (E.base.shell_injective h)
  have ho : E.base.shell j∈(E.base.outerFace j).val ∧
      E.base.shell (next j)∈(E.base.outerFace j).val := by rw [E.base.outer_labels]; simp
  have hi := E.base.inner_members j
  have hdiff : E.base.outerFace j≠E.base.innerFace j := by
    intro he
    have hm : E.base.owner (Elimination.Residual.B15SupportTargets.support E.base.word j)∈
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



end ColoredNineShellDiagram
end
end DiskCovering.N27.Lower.B15.Classification

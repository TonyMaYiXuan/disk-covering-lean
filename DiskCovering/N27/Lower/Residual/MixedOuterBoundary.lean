module

public import DiskCovering.N27.Lower.Residual.MixedOuterFaces
public import DiskCovering.N27.Lower.Geometry.Bundle00

@[expose] public section

/-!
# The actual collar satisfies the finite color-boundary equation

Each OI pair belongs to either zero or two original mixed faces.  The
exact face equivalence splits this even count into the two active-owner
circle edges and the two original shell circle edges.  The resulting F₂
equation is the pure gate `collarBoundaryCheck` used by generated outer
families.  Its soundness produces the original physical OOI face at every
active edge, including zero-weight faces in full-scope source maps.
-/
namespace DiskCovering.N27.Lower.Residual.MixedIncidence

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi Classification.ActualFaceGeometry DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} (C : ActualCompetitor R)

theorem active_owner_mem (a : Fin (active C).card) :
    C.ownerCycle.owner (activeOrder C a)∈C.owners :=
  (C.ownerCycle_exact _).mpr ⟨_,rfl⟩

theorem shell_not_owner (j : Fin C.actualBoundary.size) :
    C.actualBoundary.vertex j∉C.owners :=
  DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp
    (C.block_subset_nonowners (Finset.mem_inter.mp (C.actualBoundary.vertex_mem j)).1)

theorem active_owner_ne_shell (a : Fin (active C).card) (j : Fin C.actualBoundary.size) :
    C.ownerCycle.owner (activeOrder C a)≠C.actualBoundary.vertex j :=
  fun h => shell_not_owner C j (h ▸ active_owner_mem C a)

theorem active_owner_eq_iff (a b : Fin (active C).card) :
    C.ownerCycle.owner (activeOrder C a)=C.ownerCycle.owner (activeOrder C b) ↔ a=b :=
  (C.ownerCycle.owner_injective.comp (activeOrder C).injective).eq_iff

def supportEdge (j : Fin C.actualBoundary.size) : Edge C :=
  ⟨(C.actualBoundary.support j,C.actualBoundary.vertex j),
    C.actualBoundary.support_outer j,shell_not_owner C j,by
      let f := C.actualBoundary.outsideFace j
      have ho : C.actualBoundary.support j∈f.val := by
        rw [C.actualBoundary.outside_vertices]; simp
      have hv : C.actualBoundary.vertex j∈f.val := by
        rw [C.actualBoundary.outside_vertices]; simp
      exact C.face_adjacency f ho hv
        (fun h : C.actualBoundary.support j=C.actualBoundary.vertex j =>
          shell_not_owner C j (h ▸ C.actualBoundary.support_outer j))⟩

def supportActive (j : Fin C.actualBoundary.size) : Fin (active C).card :=
  activeIndex C (supportEdge C j)

theorem supportActive_site (j : Fin C.actualBoundary.size) :
    C.ownerCycle.owner (activeOrder C (supportActive C j))=C.actualBoundary.support j :=
  activeIndex_site C (supportEdge C j)

/-- The support coordinate is an index of its original physical owner,
not a separately chosen color attached to the same shell edge. -/
theorem supportActive_index (j : Fin C.actualBoundary.size) :
    activeOrder C (supportActive C j)=C.supportCycleIndex C.actualBoundary j := by
  apply C.ownerCycle.owner_injective
  exact (supportActive_site C j).trans (C.supportCycleIndex_label C.actualBoundary j).symm

theorem mixed_pair_parity (a : Fin (active C).card) (j : Fin C.actualBoundary.size) :
    (∑ f : Face C,if C.ownerCycle.owner (activeOrder C a)∈f.val.val ∧
      C.actualBoundary.vertex j∈f.val.val then (1 : ZMod 2) else 0)=0 := by
  let S := Finset.univ.filter (fun f : Face C =>
    C.ownerCycle.owner (activeOrder C a)∈f.val.val ∧ C.actualBoundary.vertex j∈f.val.val)
  have hc : S.card=0 ∨ S.card=2 := by
    by_cases hadj : VoronoiAdjacent C.centers
        (C.ownerCycle.owner (activeOrder C a)) (C.actualBoundary.vertex j)
    · right
      let e : Edge C := ⟨(C.ownerCycle.owner (activeOrder C a),C.actualBoundary.vertex j),
        active_owner_mem C a,shell_not_owner C j,hadj⟩
      have he : S=Finset.univ.filter (fun f : Face C => e∈incident C f) := by
        ext f
        simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,mem_incident,e]
      rw [he]
      exact edge_two C e
    · left
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      have hh := (Finset.mem_filter.mp hf).2
      exact hadj (C.face_adjacency f.val hh.1 hh.2 (active_owner_ne_shell C a j))
  have hs : (∑ f : Face C,if C.ownerCycle.owner (activeOrder C a)∈f.val.val ∧
      C.actualBoundary.vertex j∈f.val.val then (1 : ZMod 2) else 0)=(S.card : ZMod 2) := by
    simp [S]
  rw [hs]
  rcases hc with hc|hc
  · simp [hc]
  · rw [hc]
    exact ZMod.natCast_self 2

variable (ha : C.outsideBlock.card=0)
variable (hB : C.ownerCycle.count≤17) (hcount : 6≤(DiskCovering.N27.Lower.Residual.OwnerArcFilling.supporters C).card)

theorem outerFace_pair_iff (i a : Fin (active C).card) (j : Fin C.actualBoundary.size) :
    (C.ownerCycle.owner (activeOrder C a)∈(outerFace C ha hB hcount i).val.val ∧
      C.actualBoundary.vertex j∈(outerFace C ha hB hcount i).val.val) ↔
    (i=a ∨ finRotate (active C).card i=a) ∧ outerShell C ha hB hcount i=j := by
  rw [outerFace_vertices]
  simp only [Finset.mem_insert,Finset.mem_singleton,active_owner_eq_iff,
    active_owner_ne_shell,or_false]
  have h₀ := (active_owner_ne_shell C i j).symm
  have h₁ := (active_owner_ne_shell C (finRotate (active C).card i) j).symm
  simp only [h₀,h₁,false_or,C.actualBoundary.vertex.injective.eq_iff]
  tauto

theorem boundaryFace_pair_iff (q : Fin C.actualBoundary.size)
    (a : Fin (active C).card) (j : Fin C.actualBoundary.size) :
    (C.ownerCycle.owner (activeOrder C a)∈(boundaryFace C q).val.val ∧
      C.actualBoundary.vertex j∈(boundaryFace C q).val.val) ↔
    (q=j ∨ finRotate C.actualBoundary.size q=j) ∧ supportActive C q=a := by
  change (C.ownerCycle.owner (activeOrder C a)∈(C.actualBoundary.outsideFace q).val ∧
    C.actualBoundary.vertex j∈(C.actualBoundary.outsideFace q).val) ↔ _
  rw [C.actualBoundary.outside_vertices,← supportActive_site C q]
  have h₀ := (active_owner_ne_shell C (supportActive C q) j).symm
  simp only [Finset.mem_insert,Finset.mem_singleton,active_owner_ne_shell,
    active_owner_eq_iff,h₀,C.actualBoundary.vertex.injective.eq_iff,false_or,or_false]
  tauto

/-- Full actual OI face incidence, transported through the two original
cyclic label maps.  No annular source graph is an assumption. -/
theorem actual_color_boundary (a : Fin (active C).card) (j : Fin C.actualBoundary.size) :
    colorBoundary (outerShell C ha hB hcount) a j=colorBoundary (supportActive C) j a := by
  have hz := mixed_pair_parity C a j
  rw [sum_mixed_faces C ha hB hcount] at hz
  simp_rw [outerFace_pair_iff,boundaryFace_pair_iff] at hz
  rw [sum_pair_color (by have := active_card_ge_three C hcount; omega),
    sum_pair_color (by have := C.actualBoundary.size_ge_three; omega)] at hz
  exact color_eq_of_add_zero hz

section
include ha

theorem active_mem_iff_adj (a : Fin C.ownerCycle.count) :
    a∈active C ↔ ∃ j : Fin C.actualBoundary.size,
      VoronoiAdjacent C.centers (C.ownerCycle.owner a) (C.actualBoundary.vertex j) := by
  constructor
  · intro hm
    rw [← activeOrder_image C] at hm
    obtain ⟨i,_hi,hi⟩ := Finset.mem_image.mp hm
    obtain ⟨e,he⟩ := active_edge C i
    obtain ⟨j,hj⟩ := edge_inner_index_exists C ha e
    refine ⟨j,?_⟩
    rw [← hi,← he,hj]
    exact e.property.2.2
  · rintro ⟨j,hj⟩
    let e : Edge C := ⟨(C.ownerCycle.owner a,C.actualBoundary.vertex j),
      (C.ownerCycle_exact _).mpr ⟨a,rfl⟩,shell_not_owner C j,hj⟩
    have he : outerIndex C e=a := C.ownerCycle.owner_injective (outerIndex_spec C e)
    exact Finset.mem_image.mpr ⟨e,Finset.mem_univ _,he⟩

end

include ha hB hcount

/-- Every face in a checked color table is the same original physical
face.  The existential carries its actual nearest-cell witness through
`C.Face`; consumers need no continuous-arm assumption. -/
theorem checked_outer_face (color : Fin (active C).card → Fin C.actualBoundary.size)
    (hc : collarBoundaryCheck (supportActive C) color=true)
    (a : Fin (active C).card) :
    ∃ f : C.Face,f.val={C.ownerCycle.owner (activeOrder C a),
      C.ownerCycle.owner (activeOrder C (finRotate (active C).card a)),
      C.actualBoundary.vertex (color a)} := by
  have he := collarBoundaryCheck_sound (supportActive C) color
    (outerShell C ha hB hcount) hc (actual_color_boundary C ha hB hcount)
  exact ⟨(outerFace C ha hB hcount a).val,by rw [he]; exact outerFace_vertices C ha hB hcount a⟩

theorem checked_outer_faces_exact
    (color : Fin (active C).card → Fin C.actualBoundary.size)
    (hc : collarBoundaryCheck (supportActive C) color=true) (f : Face C) :
    (∃ a,f.val.val={C.ownerCycle.owner (activeOrder C a),
      C.ownerCycle.owner (activeOrder C (finRotate (active C).card a)),
      C.actualBoundary.vertex (color a)}) ∨ ∃ j,f=boundaryFace C j := by
  have he := collarBoundaryCheck_sound (supportActive C) color
    (outerShell C ha hB hcount) hc (actual_color_boundary C ha hB hcount)
  rcases face_is_outer_or_boundary C ha hB hcount f with ⟨a,hfa⟩|⟨j,hj⟩
  · left
    refine ⟨a,?_⟩
    rw [← hfa,he]
    exact outerFace_vertices C ha hB hcount a
  · exact Or.inr ⟨j,hj.symm⟩

/-- Exact adjacency for the complete active-owner collar.  Full source
and central-degree consumers use this equivalence, not just one inclusion. -/
theorem checked_owner_shell_adj_iff
    (color : Fin (active C).card → Fin C.actualBoundary.size)
    (hc : collarBoundaryCheck (supportActive C) color=true)
    (a : Fin (active C).card) (j : Fin C.actualBoundary.size) :
    VoronoiAdjacent C.centers (C.ownerCycle.owner (activeOrder C a)) (C.actualBoundary.vertex j) ↔
      collarRelated (supportActive C) color a j := by
  have he := collarBoundaryCheck_sound (supportActive C) color (outerShell C ha hB hcount)
    hc (actual_color_boundary C ha hB hcount)
  constructor
  · intro hadj
    obtain ⟨f,haf,hjf⟩ := C.actualLink_edge_has_face _ _ hadj
    simp only [Classification.ActualFaceGeometry.Face.linkTriangle_vertices] at haf hjf
    let fm : Face C := ⟨f,⟨_,Finset.mem_inter.mpr ⟨haf,active_owner_mem C a⟩⟩,
      ⟨_,Finset.mem_sdiff.mpr ⟨hjf,shell_not_owner C j⟩⟩⟩
    rcases face_is_outer_or_boundary C ha hB hcount fm with ⟨i,hi⟩|⟨q,hq⟩
    · left
      have hp : C.ownerCycle.owner (activeOrder C a)∈(outerFace C ha hB hcount i).val.val ∧
          C.actualBoundary.vertex j∈(outerFace C ha hB hcount i).val.val := by
        rw [hi]
        exact ⟨haf,hjf⟩
      have hcorner := (outerFace_pair_iff C ha hB hcount i a j).mp hp
      exact ⟨i,hcorner.1,by rw [he]; exact hcorner.2⟩
    · right
      have hp : C.ownerCycle.owner (activeOrder C a)∈(boundaryFace C q).val.val ∧
          C.actualBoundary.vertex j∈(boundaryFace C q).val.val := by
        rw [hq]
        exact ⟨haf,hjf⟩
      exact ⟨q,(boundaryFace_pair_iff C q a j).mp hp⟩
  · rintro (⟨i,hi,hij⟩|⟨q,hq,hqa⟩)
    · obtain ⟨f,hf⟩ := checked_outer_face C ha hB hcount color hc i
      apply C.face_adjacency f ?_ ?_ (active_owner_ne_shell C a j)
      · rw [hf]
        rcases hi with h|h <;> rw [h] <;> simp
      · rw [hf,hij]; simp
    · apply C.face_adjacency (boundaryFace C q).val ?_ ?_ (active_owner_ne_shell C a j)
      · exact ((boundaryFace_pair_iff C q a j).mpr ⟨hq,hqa⟩).1
      · exact ((boundaryFace_pair_iff C q a j).mpr ⟨hq,hqa⟩).2



end
end DiskCovering.N27.Lower.Residual.MixedIncidence

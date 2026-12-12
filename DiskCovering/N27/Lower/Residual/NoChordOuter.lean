module

public import DiskCovering.N27.Lower.Residual.MixedOuterBoundary
public import DiskCovering.Geometry.FiniteComplex.FiniteCircleSubset
public import DiskCovering.N27.Lower.Geometry.Bundle00

@[expose] public section

/-! With no actual owner chord, the active owner circle is the whole
original owner circle.  A finite color-boundary check therefore produces
the complete actual OOI fan directly in the original owner coordinates.
This is the common no-chord outlet used by the B14 boundary families. -/
namespace DiskCovering.N27.Lower.Residual.MixedIncidence

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi Classification.ActualFaceGeometry DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open scoped Classical
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} (C : ActualCompetitor R) (ha : C.outsideBlock.card=0)
variable (hB : C.ownerCycle.count≤17) (hcount : 6≤(DiskCovering.N27.Lower.Residual.OwnerArcFilling.supporters C).card)

def NoOwnerChord : Prop := ∀ a b : Fin C.ownerCycle.count,
  VoronoiAdjacent C.centers (C.ownerCycle.owner a) (C.ownerCycle.owner b) →
    finRotate C.ownerCycle.count a=b ∨ finRotate C.ownerCycle.count b=a

include ha hB hcount

theorem active_univ_of_no_chord (hno : NoOwnerChord C) : active C=Finset.univ := by
  have hsurj : Function.Surjective (activeOrder C) := by
    apply cyclic_embedding_surjective (active_card_ge_three C hcount)
      (activeOrder C) (activeOrder C).injective
    intro a
    let f := outerFace C ha hB hcount a
    have hne : C.ownerCycle.owner (activeOrder C a)≠
        C.ownerCycle.owner (activeOrder C (finRotate (active C).card a)) := by
      intro he
      have hi := (activeOrder C).injective (C.ownerCycle.owner_injective he)
      exact DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by have := active_card_ge_three C hcount; omega) a hi.symm
    exact hno _ _ (C.face_adjacency f.val
      (by rw [outerFace_vertices]; simp) (by rw [outerFace_vertices]; simp) hne)
  rw [← activeOrder_image C]
  apply Finset.eq_univ_of_forall
  intro i
  obtain ⟨j,hj⟩ := hsurj i
  exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩

def wholeActiveEquiv (hno : NoOwnerChord C) : Fin (active C).card ≃ Fin C.ownerCycle.count :=
  Equiv.ofBijective (activeOrder C) ⟨(activeOrder C).injective,by
    intro i
    have hi : i∈active C := by rw [active_univ_of_no_chord C ha hB hcount hno]; simp
    rw [← activeOrder_image C] at hi
    obtain ⟨j,_hj,hj⟩ := Finset.mem_image.mp hi
    exact ⟨j,hj⟩⟩

theorem wholeActive_value (hno : NoOwnerChord C) (a : Fin (active C).card) :
    (wholeActiveEquiv C ha hB hcount hno a).val=a.val :=
  ordered_full_value (active C) rfl (active_univ_of_no_chord C ha hB hcount hno) a

theorem wholeActive_next (hno : NoOwnerChord C) (a : Fin (active C).card) :
    wholeActiveEquiv C ha hB hcount hno (finRotate (active C).card a)=
      finRotate C.ownerCycle.count (wholeActiveEquiv C ha hB hcount hno a) := by
  have hc : (active C).card=C.ownerCycle.count := by
    rw [active_univ_of_no_chord C ha hB hcount hno,Finset.card_univ,Fintype.card_fin]
  apply Fin.ext
  rw [wholeActive_value,finRotate_val,finRotate_val,wholeActive_value]
  exact congrArg ((a.val+1) % ·) hc

theorem noChord_check_pull (hno : NoOwnerChord C)
    (color : Fin C.ownerCycle.count → Fin C.actualBoundary.size)
    (hc : collarBoundaryCheck (C.supportCycleIndex C.actualBoundary) color=true) :
    collarBoundaryCheck (supportActive C)
      (fun i => color (wholeActiveEquiv C ha hB hcount hno i))=true := by
  let e := wholeActiveEquiv C ha hB hcount hno
  let pulled := fun i : Fin (active C).card => color (e i)
  have hs (j : Fin C.actualBoundary.size) : e (supportActive C j)=
      C.supportCycleIndex C.actualBoundary j := supportActive_index C j
  apply decide_eq_true
  have hh := of_decide_eq_true hc
  refine ⟨?_,?_⟩
  · simpa only [pulled,image_precomp_equiv] using hh.1
  · intro i j
    rw [colorBoundary_precomp e (wholeActive_next C ha hB hcount hno)]
    rw [hh.2]
    have hm := colorBoundary_map e e.injective (supportActive C) j i
    have hfun : (fun q => e (supportActive C q))=C.supportCycleIndex C.actualBoundary := funext hs
    rw [hfun] at hm
    exact hm

theorem noChord_color_binding (hno : NoOwnerChord C)
    (color : Fin C.ownerCycle.count → Fin C.actualBoundary.size)
    (hc : collarBoundaryCheck (C.supportCycleIndex C.actualBoundary) color=true)
    (i : Fin (active C).card) :
    color (wholeActiveEquiv C ha hB hcount hno i)=outerShell C ha hB hcount i := by
  have he := collarBoundaryCheck_sound (supportActive C)
    (fun i => color (wholeActiveEquiv C ha hB hcount hno i))
    (outerShell C ha hB hcount) (noChord_check_pull C ha hB hcount hno color hc)
    (actual_color_boundary C ha hB hcount)
  exact congrFun he i

/-- The no-chord theorem in the literal original owner and shell frames.
Only the pure finite boundary gate depends on the proposed fan table. -/
theorem checked_no_chord_outer_face (hno : NoOwnerChord C)
    (color : Fin C.ownerCycle.count → Fin C.actualBoundary.size)
    (hc : collarBoundaryCheck (C.supportCycleIndex C.actualBoundary) color=true)
    (a : Fin C.ownerCycle.count) :
    ∃ f : C.Face,f.val={C.ownerCycle.owner a,
      C.ownerCycle.owner (finRotate C.ownerCycle.count a),
      C.actualBoundary.vertex (color a)} := by
  let e := wholeActiveEquiv C ha hB hcount hno
  let pulled := fun i : Fin (active C).card => color (e i)
  have hp := noChord_check_pull C ha hB hcount hno color hc
  obtain ⟨f,hf⟩ := checked_outer_face C ha hB hcount pulled hp (e.symm a)
  refine ⟨f,?_⟩
  have h₀ : activeOrder C (e.symm a)=a := e.apply_symm_apply a
  have h₁ : activeOrder C (finRotate (active C).card (e.symm a))=
      finRotate C.ownerCycle.count a := by
    have h := wholeActive_next C ha hB hcount hno (e.symm a)
    change activeOrder C (finRotate (active C).card (e.symm a))=
      finRotate C.ownerCycle.count (e (e.symm a)) at h
    simpa only [Equiv.apply_symm_apply] using h
  have hcol : pulled (e.symm a)=color a := by simp only [pulled,Equiv.apply_symm_apply]
  simpa only [h₀,h₁,hcol] using hf

/-- All actual mixed faces are in the checked original-coordinate fan
or in the original OII family.  This is the completeness direction
needed when a later checker uses an exact shell degree. -/
theorem checked_no_chord_mixed_complete (hno : NoOwnerChord C)
    (color : Fin C.ownerCycle.count → Fin C.actualBoundary.size)
    (hc : collarBoundaryCheck (C.supportCycleIndex C.actualBoundary) color=true)
    (f : Face C) :
    (∃ a,f.val.val={C.ownerCycle.owner a,
      C.ownerCycle.owner (finRotate C.ownerCycle.count a),
      C.actualBoundary.vertex (color a)}) ∨ ∃ j,f=boundaryFace C j := by
  rcases face_is_outer_or_boundary C ha hB hcount f with ⟨i,hi⟩|⟨j,hj⟩
  · left
    let e := wholeActiveEquiv C ha hB hcount hno
    refine ⟨e i,?_⟩
    rw [← hi,outerFace_vertices]
    have hnext := wholeActive_next C ha hB hcount hno i
    have hcol := noChord_color_binding C ha hB hcount hno color hc i
    change _={C.ownerCycle.owner (activeOrder C i),
      C.ownerCycle.owner (finRotate C.ownerCycle.count (e i)),
      C.actualBoundary.vertex (color (e i))}
    rw [← hnext,hcol]
    rfl
  · exact Or.inr ⟨j,hj.symm⟩

/-- Exact OI adjacency, including the converse which prevents an
unlisted owner neighbor from inflating a later central degree. -/
theorem no_chord_owner_shell_adj_iff (hno : NoOwnerChord C)
    (color : Fin C.ownerCycle.count → Fin C.actualBoundary.size)
    (hc : collarBoundaryCheck (C.supportCycleIndex C.actualBoundary) color=true)
    (a : Fin C.ownerCycle.count) (j : Fin C.actualBoundary.size) :
    VoronoiAdjacent C.centers (C.ownerCycle.owner a) (C.actualBoundary.vertex j) ↔
      collarRelated (C.supportCycleIndex C.actualBoundary) color a j := by
  have ho : C.ownerCycle.owner a∈C.owners := (C.ownerCycle_exact _).mpr ⟨a,rfl⟩
  have hn : C.ownerCycle.owner a≠C.actualBoundary.vertex j :=
    fun h => shell_not_owner C j (h ▸ ho)
  constructor
  · intro hadj
    obtain ⟨f,haf,hjf⟩ := C.actualLink_edge_has_face _ _ hadj
    simp only [Classification.ActualFaceGeometry.Face.linkTriangle_vertices] at haf hjf
    let fm : Face C := ⟨f,⟨_,Finset.mem_inter.mpr ⟨haf,ho⟩⟩,
      ⟨_,Finset.mem_sdiff.mpr ⟨hjf,shell_not_owner C j⟩⟩⟩
    rcases checked_no_chord_mixed_complete C ha hB hcount hno color hc fm with
      ⟨i,hi⟩|⟨q,hq⟩
    · left
      have hown₀ : C.ownerCycle.owner i∈C.owners := (C.ownerCycle_exact _).mpr ⟨i,rfl⟩
      have hown₁ : C.ownerCycle.owner (finRotate C.ownerCycle.count i)∈C.owners :=
        (C.ownerCycle_exact _).mpr ⟨_,rfl⟩
      change f.val=_ at hi
      rw [hi] at haf hjf
      simp only [Finset.mem_insert,Finset.mem_singleton] at haf hjf
      have howner : i=a ∨ finRotate C.ownerCycle.count i=a := by
        rcases haf with h|h|h
        · exact Or.inl (C.ownerCycle.owner_injective h).symm
        · exact Or.inr (C.ownerCycle.owner_injective h).symm
        · exact False.elim (shell_not_owner C (color i) (h ▸ ho))
      have hshell : color i=j := by
        rcases hjf with h|h|h
        · exact False.elim (shell_not_owner C j (h.symm ▸ hown₀))
        · exact False.elim (shell_not_owner C j (h.symm ▸ hown₁))
        · exact (C.actualBoundary.vertex.injective h).symm
      exact ⟨i,howner,hshell⟩
    · right
      have hf : f=C.actualBoundary.outsideFace q := congrArg Subtype.val hq
      rw [hf,C.actualBoundary.outside_vertices] at haf hjf
      simp only [Finset.mem_insert,Finset.mem_singleton] at haf hjf
      have hs : C.actualBoundary.support q=C.ownerCycle.owner a := by
        rcases haf with h|h|h
        · exact False.elim (shell_not_owner C q (h ▸ ho))
        · exact False.elim (shell_not_owner C _ (h ▸ ho))
        · exact h.symm
      have hsupport : C.supportCycleIndex C.actualBoundary q=a :=
        C.ownerCycle.owner_injective ((C.supportCycleIndex_label C.actualBoundary q).trans hs)
      have hpair : q=j ∨ finRotate C.actualBoundary.size q=j := by
        rcases hjf with h|h|h
        · exact Or.inl (C.actualBoundary.vertex.injective h).symm
        · exact Or.inr (C.actualBoundary.vertex.injective h).symm
        · exact False.elim (shell_not_owner C j (h.symm ▸ C.actualBoundary.support_outer q))
      exact ⟨q,hpair,hsupport⟩
  · rintro (⟨i,hi,hij⟩|⟨q,hq,hqa⟩)
    · obtain ⟨f,hf⟩ := checked_no_chord_outer_face C ha hB hcount hno color hc i
      apply C.face_adjacency f ?_ ?_ hn
      · rw [hf]
        rcases hi with h|h <;> rw [h] <;> simp
      · rw [hf,hij]; simp
    · let f := C.actualBoundary.outsideFace q
      apply C.face_adjacency f ?_ ?_ hn
      · rw [C.actualBoundary.outside_vertices,
          ← C.supportCycleIndex_label C.actualBoundary q,hqa]; simp
      · rw [C.actualBoundary.outside_vertices]
        rcases hq with h|h <;> rw [h] <;> simp



end
end DiskCovering.N27.Lower.Residual.MixedIncidence

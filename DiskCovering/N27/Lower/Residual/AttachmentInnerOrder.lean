module

public import DiskCovering.N27.Lower.Residual.AttachmentBoundary
public import DiskCovering.N27.Lower.Residual.MixedInnerOrder

@[expose] public section

/-! Project the main actual mixed circle to the original shell.  The
single outside label is sent to its unique block neighbor when that
neighbor exists.  An outside-to-block transition is therefore stationary;
the only nonstationary transitions are the original OII shell faces,
each exactly once.  This is only a finite-word projection: no virtual
triangle is asserted to be an actual geometric face. -/
namespace DiskCovering.N27.Lower.Residual.AttachmentBoundary
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi Classification.ActualFaceGeometry DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} (C : ActualCompetitor R) (ha : C.outsideBlock.card=1)

def outsideRoot : Fin C.actualBoundary.size :=
  if h : ∃ j : Fin C.actualBoundary.size,
      VoronoiAdjacent C.centers (outside C ha) (C.actualBoundary.vertex j)
    then h.choose else base C

theorem outsideRoot_eq (j : Fin C.actualBoundary.size)
    (hj : VoronoiAdjacent C.centers (outside C ha) (C.actualBoundary.vertex j)) :
    outsideRoot C ha=j := by
  have hex : ∃ q : Fin C.actualBoundary.size,
      VoronoiAdjacent C.centers (outside C ha) (C.actualBoundary.vertex q) := ⟨j,hj⟩
  unfold outsideRoot
  rw [dite_eq_left hex]
  apply C.actualBoundary.vertex.injective
  exact C.outside_neighbor_unique
    (Finset.mem_inter.mp (C.actualBoundary.vertex_mem hex.choose)).1
    (Finset.mem_inter.mp (C.actualBoundary.vertex_mem j)).1
    (mem_interiorSites.mpr (outside_nonowner C ha)) (outside_not_block C ha)
    hex.choose_spec hj

theorem edge_inner_shell (e : DiskCovering.N27.Lower.Residual.MixedIncidence.Edge C) (hne : e.val.2≠outside C ha) :
    e.val.2∈C.interfaceShell := by
  have hb : e.val.2∈C.block := (nonowner_cases C ha e.property.2.1).resolve_right hne
  have hs : e.val.2∈shellSites C.centers :=
    Finset.mem_filter.mpr ⟨mem_interiorSites.mpr e.property.2.1,
      e.val.1,e.property.1,voronoiDualGraph_symmetric C.centers e.property.2.2⟩
  exact Finset.mem_inter.mpr ⟨hb,hs⟩

theorem edge_inner_index_exists (e : DiskCovering.N27.Lower.Residual.MixedIncidence.Edge C)
    (hne : e.val.2≠outside C ha) :
    ∃ j : Fin C.actualBoundary.size,C.actualBoundary.vertex j=e.val.2 := by
  have hm := edge_inner_shell C ha e hne
  change e.val.2 ∈ C.block ∩ shellSites C.centers at hm
  rw [← C.actualBoundary.vertex_image] at hm
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hm
  exact ⟨j,hj⟩

def innerIndex (e : DiskCovering.N27.Lower.Residual.MixedIncidence.Edge C) : Fin C.actualBoundary.size :=
  if h : e.val.2=outside C ha then outsideRoot C ha
    else (edge_inner_index_exists C ha e h).choose

theorem innerIndex_binding (e : DiskCovering.N27.Lower.Residual.MixedIncidence.Edge C)
    (hne : e.val.2≠outside C ha) : C.actualBoundary.vertex (innerIndex C ha e)=e.val.2 := by
  simp only [innerIndex,dite_eq_right hne]
  exact (edge_inner_index_exists C ha e hne).choose_spec

theorem innerIndex_outside (e : DiskCovering.N27.Lower.Residual.MixedIncidence.Edge C) (he : e.val.2=outside C ha) :
    innerIndex C ha e=outsideRoot C ha := by simp only [innerIndex,dite_eq_left he]

theorem innerIndex_shell (e : DiskCovering.N27.Lower.Residual.MixedIncidence.Edge C) (j : Fin C.actualBoundary.size)
    (he : e.val.2=C.actualBoundary.vertex j) : innerIndex C ha e=j := by
  have hn : e.val.2≠outside C ha := by
    intro h
    have hm : e.val.2∈C.block := by
      rw [he]
      exact (Finset.mem_inter.mp (C.actualBoundary.vertex_mem j)).1
    exact outside_not_block C ha (h ▸ hm)
  apply C.actualBoundary.vertex.injective
  exact (innerIndex_binding C ha e hn).trans he

theorem innerIndex_eq_of_label (e d : DiskCovering.N27.Lower.Residual.MixedIncidence.Edge C) (he : e.val.2=d.val.2) :
    innerIndex C ha e=innerIndex C ha d := by
  by_cases hx : e.val.2=outside C ha
  · rw [innerIndex_outside C ha e hx,innerIndex_outside C ha d (he.symm.trans hx)]
  · have hd : d.val.2≠outside C ha := fun h => hx (he.trans h)
    apply C.actualBoundary.vertex.injective
    rw [innerIndex_binding C ha e hx,innerIndex_binding C ha d hd]
    exact he

theorem innerIndex_eq_of_outside_edge (e d : DiskCovering.N27.Lower.Residual.MixedIncidence.Edge C)
    (he : e.val.2=outside C ha) (hadj : VoronoiAdjacent C.centers e.val.2 d.val.2) :
    innerIndex C ha e=innerIndex C ha d := by
  have hd : d.val.2≠outside C ha := fun h => hadj.1 (he.trans h.symm)
  have hroot : outsideRoot C ha=innerIndex C ha d := by
    apply outsideRoot_eq C ha (innerIndex C ha d)
    rw [innerIndex_binding C ha d hd,← he]
    exact hadj
  exact (innerIndex_outside C ha e he).trans hroot

def innerWord (i : Fin (cycle C).length) : Fin C.actualBoundary.size :=
  innerIndex C ha ((cycle C).vertex i).val

theorem transition_nonstationary (i : Fin (cycle C).length)
    (hi : innerWord C ha i≠innerWord C ha (finRotate (cycle C).length i)) :
    ∃ j : Fin C.actualBoundary.size, cycleFace C i=boundaryFace C ha j ∧
      s(innerWord C ha i,innerWord C ha (finRotate (cycle C).length i))=
        s(j,finRotate C.actualBoundary.size j) := by
  let K := cycle C
  let e := (K.vertex i).val
  let d := (K.vertex (finRotate K.length i)).val
  let f := (cycleFace C i).val
  have hm := transition_incident C i
  have he := (DiskCovering.N27.Lower.Residual.MixedIncidence.mem_incident C f e).mp hm.1
  have hd := (DiskCovering.N27.Lower.Residual.MixedIncidence.mem_incident C f d).mp hm.2
  have hne : e.val.2≠d.val.2 := fun h => hi (innerIndex_eq_of_label C ha e d h)
  have hadj := C.face_adjacency f.val he.2 hd.2 hne
  have heX : e.val.2≠outside C ha := fun h =>
    hi (innerIndex_eq_of_outside_edge C ha e d h hadj)
  have hdX : d.val.2≠outside C ha := fun h =>
    hi (innerIndex_eq_of_outside_edge C ha d e h
      (voronoiDualGraph_symmetric C.centers hadj)).symm
  have heB := (nonowner_cases C ha e.property.2.1).resolve_right heX
  have hdB := (nonowner_cases C ha d.property.2.1).resolve_right hdX
  obtain ⟨j,hf,hj⟩ := two_block_are_boundary C f.val hne he.2 hd.2 he.1
    heB hdB e.property.1
  refine ⟨j,Subtype.ext (Subtype.ext hf),?_⟩
  rcases hj with ⟨hleft,hright⟩|⟨hright,hleft⟩
  · have h₀ : innerWord C ha i=j := innerIndex_shell C ha e j hleft
    have h₁ : innerWord C ha (finRotate K.length i)=
        finRotate C.actualBoundary.size j := innerIndex_shell C ha d _ hright
    exact Sym2.eq_iff.mpr (Or.inl ⟨h₀,h₁⟩)
  · have h₀ : innerWord C ha i=finRotate C.actualBoundary.size j :=
      innerIndex_shell C ha e _ hleft
    have h₁ : innerWord C ha (finRotate K.length i)=j := innerIndex_shell C ha d j hright
    exact Sym2.eq_iff.mpr (Or.inr ⟨h₀,h₁⟩)

theorem transition_boundary_nonstationary (i : Fin (cycle C).length)
    (j : Fin C.actualBoundary.size) (hf : cycleFace C i=boundaryFace C ha j) :
    innerWord C ha i≠innerWord C ha (finRotate (cycle C).length i) := by
  let K := cycle C
  let e := (K.vertex i).val
  let d := (K.vertex (finRotate K.length i)).val
  have hm := transition_incident C i
  have he := (DiskCovering.N27.Lower.Residual.MixedIncidence.mem_incident C (cycleFace C i).val e).mp hm.1
  have hd := (DiskCovering.N27.Lower.Residual.MixedIncidence.mem_incident C (cycleFace C i).val d).mp hm.2
  rw [hf] at he hd
  have ho₀ := DiskCovering.N27.Lower.Residual.MixedIncidence.boundaryFace_owner C j e.property.1 he.1
  have ho₁ := DiskCovering.N27.Lower.Residual.MixedIncidence.boundaryFace_owner C j d.property.1 hd.1
  have heI : e.val.2∈({C.actualBoundary.vertex j,
      C.actualBoundary.vertex (finRotate C.actualBoundary.size j)} :
        Finset (Fin C.siteCount)) := by
    rw [← DiskCovering.N27.Lower.Residual.MixedIncidence.boundaryFace_inner_set C j]
    exact Finset.mem_sdiff.mpr ⟨he.2,e.property.2.1⟩
  have hdI : d.val.2∈({C.actualBoundary.vertex j,
      C.actualBoundary.vertex (finRotate C.actualBoundary.size j)} :
        Finset (Fin C.siteCount)) := by
    rw [← DiskCovering.N27.Lower.Residual.MixedIncidence.boundaryFace_inner_set C j]
    exact Finset.mem_sdiff.mpr ⟨hd.2,d.property.2.1⟩
  have heX : e.val.2≠outside C ha := by
    intro h
    have hn (q : Fin C.actualBoundary.size) : C.actualBoundary.vertex q≠outside C ha := by
      intro hq
      exact outside_not_block C ha (hq ▸ (Finset.mem_inter.mp (C.actualBoundary.vertex_mem q)).1)
    simp only [Finset.mem_insert,Finset.mem_singleton] at heI
    rcases heI with heI|heI <;> exact hn _ (heI.symm.trans h)
  have hdX : d.val.2≠outside C ha := by
    intro h
    have hn (q : Fin C.actualBoundary.size) : C.actualBoundary.vertex q≠outside C ha := by
      intro hq
      exact outside_not_block C ha (hq ▸ (Finset.mem_inter.mp (C.actualBoundary.vertex_mem q)).1)
    simp only [Finset.mem_insert,Finset.mem_singleton] at hdI
    rcases hdI with hdI|hdI <;> exact hn _ (hdI.symm.trans h)
  intro hi
  have hinner : e.val.2=d.val.2 := by
    rw [← innerIndex_binding C ha e heX,← innerIndex_binding C ha d hdX]
    exact congrArg C.actualBoundary.vertex hi
  have hedge : K.vertex i=K.vertex (finRotate K.length i) :=
    Subtype.ext (Subtype.ext (Prod.ext (ho₀.trans ho₁.symm) hinner))
  exact (system C).transition_vertices_ne K i hedge

theorem inner_steps (i : Fin (cycle C).length) :
    innerWord C ha i=innerWord C ha (finRotate (cycle C).length i) ∨
    innerWord C ha (finRotate (cycle C).length i)=
      finRotate C.actualBoundary.size (innerWord C ha i) ∨
    innerWord C ha i=finRotate C.actualBoundary.size
      (innerWord C ha (finRotate (cycle C).length i)) := by
  by_cases he : innerWord C ha i=innerWord C ha (finRotate (cycle C).length i)
  · exact Or.inl he
  · obtain ⟨j,_hf,hj⟩ := transition_nonstationary C ha i he
    rcases Sym2.eq_iff.mp hj with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
    · exact Or.inr (Or.inl (by rw [h₀,h₁]))
    · exact Or.inr (Or.inr (by rw [h₀,h₁]))

theorem inner_steps_unique (i j : Fin (cycle C).length)
    (hi : innerWord C ha i≠innerWord C ha (finRotate (cycle C).length i))
    (hj : innerWord C ha j≠innerWord C ha (finRotate (cycle C).length j))
    (he : s(innerWord C ha i,innerWord C ha (finRotate (cycle C).length i))=
      s(innerWord C ha j,innerWord C ha (finRotate (cycle C).length j))) : i=j := by
  obtain ⟨a,hfa,hpairA⟩ := transition_nonstationary C ha i hi
  obtain ⟨b,hfb,hpairB⟩ := transition_nonstationary C ha j hj
  have hab : a=b := DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.pair_index_injective C.actualBoundary.size_ge_three
    (hpairA.symm.trans (he.trans hpairB))
  exact cycleFace_injective C (hfa.trans (by rw [hab];exact hfb.symm))

theorem inner_steps_cover (j : Fin C.actualBoundary.size) :
    ∃ i : Fin (cycle C).length,
      s(innerWord C ha i,innerWord C ha (finRotate (cycle C).length i))=
        s(j,finRotate C.actualBoundary.size j) := by
  obtain ⟨i,hf⟩ := cycleFace_surjective C (boundaryFace C ha j)
  obtain ⟨q,hq,hpair⟩ := transition_nonstationary C ha i
    (transition_boundary_nonstationary C ha i j hf)
  have he : q=j := boundaryFace_injective C ha (hq.symm.trans hf)
  exact ⟨i,by simpa only [he] using hpair⟩

theorem inner_orientation :
    (∀ i,innerWord C ha i=innerWord C ha (finRotate (cycle C).length i) ∨
      innerWord C ha (finRotate (cycle C).length i)=
        finRotate C.actualBoundary.size (innerWord C ha i)) ∨
    (∀ i,innerWord C ha i=innerWord C ha (finRotate (cycle C).length i) ∨
      innerWord C ha i=finRotate C.actualBoundary.size
        (innerWord C ha (finRotate (cycle C).length i))) :=
  cyclic_word_ring_orientation C.actualBoundary.size_ge_three (innerWord C ha)
    (inner_steps C ha) (inner_steps_unique C ha) (inner_steps_cover C ha)

end
end DiskCovering.N27.Lower.Residual.AttachmentBoundary

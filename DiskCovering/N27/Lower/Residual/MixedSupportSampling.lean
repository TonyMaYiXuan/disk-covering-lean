module

public import DiskCovering.N27.Lower.Residual.MixedOuterOrder
public import DiskCovering.Geometry.FiniteComplex.FiniteCircularSampling

@[expose] public section

/-!
# Exact sampling of actual OII faces from a cut mixed circle

The selected positions are exactly the nonstationary inner steps.
Their sorted list is in bijection with all original shell edges, and its
owner value is the original support label of that very OII face.
-/
namespace DiskCovering.N27.Lower.Residual.MixedSupportSampling
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi Classification.ActualFaceGeometry DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open DiskCovering.N27.Lower.Residual.MixedIncidence
open scoped Classical
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} (C : ActualCompetitor R) (ha : C.outsideBlock.card=0)
variable (start : Fin (actualMixedCycle C ha).length)

def innerAt (i : Fin (actualMixedCycle C ha).length) : Fin C.actualBoundary.size :=
  innerWord C ha (rotateAt start i)

def outerAt (i : Fin (actualMixedCycle C ha).length) : Fin (active C).card :=
  outerWord C ha (rotateAt start i)

def selected : Finset (Fin (actualMixedCycle C ha).length) := changes (innerAt C ha start)

theorem selected_nonstationary (p : ↥(selected C ha start)) :
    innerWord C ha (rotateAt start p.val)≠
      innerWord C ha (finRotate (actualMixedCycle C ha).length (rotateAt start p.val)) := by
  have hp := p.property
  simp only [selected,changes,Finset.mem_filter,Finset.mem_univ,true_and] at hp
  simpa only [innerAt,rotateAt_next] using hp

def shellIndex (p : ↥(selected C ha start)) : Fin C.actualBoundary.size :=
  Classical.choose (transition_nonstationary C ha (rotateAt start p.val)
    (selected_nonstationary C ha start p))

theorem shellIndex_face (p : ↥(selected C ha start)) :
    cycleFace C ha (rotateAt start p.val)=boundaryFace C (shellIndex C ha start p) :=
  (Classical.choose_spec (transition_nonstationary C ha (rotateAt start p.val)
    (selected_nonstationary C ha start p))).1

theorem shellIndex_pair (p : ↥(selected C ha start)) :
    s(innerAt C ha start p.val,
      innerAt C ha start (finRotate (actualMixedCycle C ha).length p.val))=
      s(shellIndex C ha start p,finRotate C.actualBoundary.size (shellIndex C ha start p)) := by
  have h := (Classical.choose_spec (transition_nonstationary C ha (rotateAt start p.val)
    (selected_nonstationary C ha start p))).2
  simpa only [innerAt,rotateAt_next,shellIndex] using h

theorem shellIndex_bijective : Function.Bijective (shellIndex C ha start) := by
  constructor
  · intro p q he
    apply Subtype.ext
    apply (rotateAt_bijective start).1
    apply cycleFace_injective C ha
    rw [shellIndex_face,shellIndex_face,he]
  · intro j
    obtain ⟨i,hf⟩ := cycleFace_surjective C ha (boundaryFace C j)
    obtain ⟨p,hp⟩ := (rotateAt_bijective start).2 i
    have hsel : p∈selected C ha start := by
      simp only [selected,changes,Finset.mem_filter,Finset.mem_univ,true_and]
      have hn := transition_boundary_nonstationary C ha i j hf
      simpa only [innerAt,rotateAt_next,hp] using hn
    refine ⟨⟨p,hsel⟩,?_⟩
    apply boundaryFace_injective C
    exact (shellIndex_face C ha start ⟨p,hsel⟩).symm.trans
      (by rw [hp]; exact hf)

theorem selected_card : (selected C ha start).card=C.actualBoundary.size := by
  have h := Fintype.card_congr (Equiv.ofBijective
    (shellIndex C ha start) (shellIndex_bijective C ha start))
  simpa only [Fintype.card_coe,Fintype.card_fin] using h

def position : Fin C.actualBoundary.size ↪o Fin (actualMixedCycle C ha).length :=
  (selected C ha start).orderEmbOfFin (selected_card C ha start)

def sampleIndex (j : Fin C.actualBoundary.size) : Fin C.actualBoundary.size :=
  shellIndex C ha start ⟨position C ha start j,
    (selected C ha start).orderEmbOfFin_mem (selected_card C ha start) j⟩

theorem sampleIndex_pair (j : Fin C.actualBoundary.size) :
    s(innerAt C ha start (position C ha start j),
      innerAt C ha start (finRotate (actualMixedCycle C ha).length (position C ha start j)))=
      s(sampleIndex C ha start j,finRotate C.actualBoundary.size (sampleIndex C ha start j)) :=
  shellIndex_pair C ha start _

theorem sampleIndex_face (j : Fin C.actualBoundary.size) :
    cycleFace C ha (rotateAt start (position C ha start j))=
      boundaryFace C (sampleIndex C ha start j) := shellIndex_face C ha start _

def supportIndex (q : Fin C.actualBoundary.size) : Fin C.ownerCycle.count :=
  C.supportCycleIndex C.actualBoundary q

/-- Both sides name the very same original physical owner. -/
theorem sample_support_index (j : Fin C.actualBoundary.size) :
    supportIndex C (sampleIndex C ha start j)=
      activeOrder C (outerAt C ha start (position C ha start j)) := by
  let p := position C ha start j
  let o := C.ownerCycle.owner (activeOrder C (outerAt C ha start p))
  have ho : o∈C.owners := (C.ownerCycle_exact _).mpr ⟨_,rfl⟩
  have hof : o∈(boundaryFace C (sampleIndex C ha start j)).val.val := by
    rw [← sampleIndex_face C ha start j]
    have hm := (system C).transitionFace_incident (actualMixedCycle C ha) (rotateAt start p)
    have h := ((mem_incident C (cycleFace C ha (rotateAt start p)) _).mp hm.1).1
    simpa only [o,outerAt,outerWord_spec] using h
  have he := boundaryFace_owner C (sampleIndex C ha start j) ho hof
  apply C.ownerCycle.owner_injective
  exact (C.supportCycleIndex_label C.actualBoundary _).trans he.symm

theorem sample_forward
    (hfor : ∀ i,innerAt C ha start i=
        innerAt C ha start (finRotate (actualMixedCycle C ha).length i) ∨
      innerAt C ha start (finRotate (actualMixedCycle C ha).length i)=
        finRotate C.actualBoundary.size (innerAt C ha start i))
    (j : Fin C.actualBoundary.size) :
    sampleIndex C ha start j=(finRotate C.actualBoundary.size)^[j.val]
      (innerAt C ha start ⟨0,by have := (actualMixedCycle C ha).length_ge_three; omega⟩) := by
  let p := position C ha start j
  have hp : p∈changes (innerAt C ha start) :=
    (selected C ha start).orderEmbOfFin_mem (selected_card C ha start) j
  have hchange : innerAt C ha start p ≠
      innerAt C ha start (finRotate (actualMixedCycle C ha).length p) := by
    simp only [changes,Finset.mem_filter,Finset.mem_univ,true_and] at hp
    exact hp
  have hnext := (hfor p).resolve_left hchange
  have hpair := sampleIndex_pair C ha start j
  rw [hnext] at hpair
  have hlabel := DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.pair_index_injective C.actualBoundary.size_ge_three hpair
  have hstep (i : Fin (actualMixedCycle C ha).length) :
      innerAt C ha start (finRotate (actualMixedCycle C ha).length i)=innerAt C ha start i ∨
      innerAt C ha start (finRotate (actualMixedCycle C ha).length i)=
        finRotate C.actualBoundary.size (innerAt C ha start i) :=
    (hfor i).elim (fun h => Or.inl h.symm) Or.inr
  exact hlabel.symm.trans (sample_changes
    (by have := (actualMixedCycle C ha).length_ge_three; omega)
    (innerAt C ha start) (finRotate C.actualBoundary.size) hstep
    (selected_card C ha start) j)

theorem sample_backward
    (hback : ∀ i,innerAt C ha start i=
        innerAt C ha start (finRotate (actualMixedCycle C ha).length i) ∨
      innerAt C ha start i=finRotate C.actualBoundary.size
        (innerAt C ha start (finRotate (actualMixedCycle C ha).length i)))
    (j : Fin C.actualBoundary.size) :
    sampleIndex C ha start j=((finRotate C.actualBoundary.size).symm)^[j.val]
      ((finRotate C.actualBoundary.size).symm
        (innerAt C ha start ⟨0,by have := (actualMixedCycle C ha).length_ge_three; omega⟩)) := by
  let p := position C ha start j
  let nxt := finRotate (actualMixedCycle C ha).length p
  let prev := (finRotate C.actualBoundary.size).symm
  have hp : p∈changes (innerAt C ha start) :=
    (selected C ha start).orderEmbOfFin_mem (selected_card C ha start) j
  have hchange : innerAt C ha start p ≠
      innerAt C ha start (finRotate (actualMixedCycle C ha).length p) := by
    simp only [changes,Finset.mem_filter,Finset.mem_univ,true_and] at hp
    exact hp
  have hnext := (hback p).resolve_left hchange
  have hpair := sampleIndex_pair C ha start j
  have hpair' : s(innerAt C ha start nxt,
      finRotate C.actualBoundary.size (innerAt C ha start nxt))=
      s(sampleIndex C ha start j,finRotate C.actualBoundary.size (sampleIndex C ha start j)) := by
    rw [← hnext]
    simpa only [Sym2.eq_swap] using hpair
  have hlabel := DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.pair_index_injective C.actualBoundary.size_ge_three hpair'
  have hprev : innerAt C ha start nxt=prev (innerAt C ha start p) := by
    simpa only [prev,nxt,Equiv.symm_apply_apply] using (congrArg prev hnext).symm
  have hstep (i : Fin (actualMixedCycle C ha).length) :
      innerAt C ha start (finRotate (actualMixedCycle C ha).length i)=innerAt C ha start i ∨
      innerAt C ha start (finRotate (actualMixedCycle C ha).length i)=prev (innerAt C ha start i) := by
    rcases hback i with h|h
    · exact Or.inl h.symm
    · right
      simpa only [prev,Equiv.symm_apply_apply] using (congrArg prev h).symm
  have hlift := sample_changes
    (by have := (actualMixedCycle C ha).length_ge_three; omega)
    (innerAt C ha start) prev hstep (selected_card C ha start) j
  calc
    sampleIndex C ha start j=innerAt C ha start nxt := hlabel.symm
    _ = prev (innerAt C ha start p) := hprev
    _ = prev (prev^[j.val]
        (innerAt C ha start ⟨0,by have := (actualMixedCycle C ha).length_ge_three; omega⟩)) :=
      congrArg prev hlift
    _ = _ := by
      rw [← Function.iterate_succ_apply' prev j.val,Function.iterate_succ_apply prev j.val]



end
end DiskCovering.N27.Lower.Residual.MixedSupportSampling

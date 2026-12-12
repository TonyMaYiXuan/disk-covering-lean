module

public import DiskCovering.N27.Lower.Residual.MixedCycle
public import DiskCovering.Geometry.FiniteComplex.FiniteRingWord

@[expose] public section

/-!
# The mixed collar visits the original shell in one common direction

Project each original OI edge of the complete mixed cycle to its physical
shell endpoint. OOI transitions keep this endpoint; OII transitions use
one actual shell edge. The OII-face identity and face bijection prove that
all and only the original shell edges occur, each once. The common finite
ring-word theorem therefore gives one direction for every nonstationary
step. No polar sorting or supplied cyclic order of support owners occurs.
-/
namespace DiskCovering.N27.Lower.Residual.MixedIncidence
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi Classification.ActualFaceGeometry DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R) (ha : C.outsideBlock.card=0)

include ha in
theorem edge_inner_index_exists (e : Edge C) :
    ∃ j : Fin C.actualBoundary.size,C.actualBoundary.vertex j=e.val.2 := by
  have hmem := edge_inner_shell C ha e
  have himage : Finset.univ.image C.actualBoundary.vertex=C.interfaceShell :=
    C.actualBoundary.vertex_image
  rw [← himage] at hmem
  obtain ⟨j,_hj,hj⟩ := Finset.mem_image.mp hmem
  exact ⟨j,hj⟩

def innerIndex (e : Edge C) : Fin C.actualBoundary.size :=
  Classical.choose (edge_inner_index_exists C ha e)

theorem innerIndex_spec (e : Edge C) :
    C.actualBoundary.vertex (innerIndex C ha e)=e.val.2 :=
  Classical.choose_spec (edge_inner_index_exists C ha e)

def innerWord (i : Fin (actualMixedCycle C ha).length) : Fin C.actualBoundary.size :=
  innerIndex C ha ((actualMixedCycle C ha).vertex i)

theorem innerWord_spec (i : Fin (actualMixedCycle C ha).length) :
    C.actualBoundary.vertex (innerWord C ha i)=((actualMixedCycle C ha).vertex i).val.2 :=
  innerIndex_spec C ha _

def cycleFace (i : Fin (actualMixedCycle C ha).length) : Face C :=
  (system C).transitionFace (actualMixedCycle C ha) i

theorem cycleFace_injective : Function.Injective (cycleFace C ha) :=
  (system C).transitionFace_injective (actualMixedCycle C ha)

theorem cycleFace_surjective : Function.Surjective (cycleFace C ha) :=
  (system C).transitionFace_surjective (actualMixedCycle C ha)

theorem transition_nonstationary (i : Fin (actualMixedCycle C ha).length)
    (hi : innerWord C ha i≠innerWord C ha
      (finRotate (actualMixedCycle C ha).length i)) :
    ∃ j : Fin C.actualBoundary.size, cycleFace C ha i=boundaryFace C j ∧
      s(innerWord C ha i,innerWord C ha (finRotate (actualMixedCycle C ha).length i))=
        s(j,finRotate C.actualBoundary.size j) := by
  let K := actualMixedCycle C ha
  let e := K.vertex i
  let d := K.vertex (finRotate K.length i)
  let f := cycleFace C ha i
  have hm := (system C).transitionFace_incident K i
  have he := (mem_incident C f e).mp hm.1
  have hd := (mem_incident C f d).mp hm.2
  have hne : e.val.2≠d.val.2 := by
    intro h
    apply hi
    apply C.actualBoundary.vertex.injective
    rw [innerWord_spec,innerWord_spec]
    exact h
  obtain ⟨j,hf,hj⟩ := two_nonowners_are_boundary C ha f.val hne he.2 hd.2 he.1
    e.property.2.1 d.property.2.1 e.property.1
  refine ⟨j,Subtype.ext hf,?_⟩
  rcases hj with ⟨hleft,hright⟩|⟨hright,hleft⟩
  · have h₀ : innerWord C ha i=j := by
      apply C.actualBoundary.vertex.injective
      exact (innerWord_spec C ha i).trans hleft
    have h₁ : innerWord C ha (finRotate K.length i)=finRotate C.actualBoundary.size j := by
      apply C.actualBoundary.vertex.injective
      exact (innerWord_spec C ha _).trans hright
    exact Sym2.eq_iff.mpr (Or.inl ⟨h₀,h₁⟩)
  · have h₀ : innerWord C ha i=finRotate C.actualBoundary.size j := by
      apply C.actualBoundary.vertex.injective
      exact (innerWord_spec C ha i).trans hleft
    have h₁ : innerWord C ha (finRotate K.length i)=j := by
      apply C.actualBoundary.vertex.injective
      exact (innerWord_spec C ha _).trans hright
    exact Sym2.eq_iff.mpr (Or.inr ⟨h₀,h₁⟩)

/-- A physical OII face has exactly one physical owner, its original
support label. This statement keeps the face object fixed. -/
theorem boundaryFace_owner (j : Fin C.actualBoundary.size) {o : Fin C.siteCount}
    (ho : o∈C.owners) (hof : o∈(boundaryFace C j).val.val) :
    o=C.actualBoundary.support j := by
  change o∈(C.actualBoundary.outsideFace j).val at hof
  rw [C.actualBoundary.outside_vertices] at hof
  simp only [Finset.mem_insert,Finset.mem_singleton] at hof
  have hn (q : Fin C.actualBoundary.size) : C.actualBoundary.vertex q∉C.owners :=
    mem_interiorSites.mp (C.block_subset_nonowners
      (Finset.mem_inter.mp (C.actualBoundary.vertex_mem q)).1)
  rcases hof with he|he|he
  · exact False.elim (hn j (he ▸ ho))
  · exact False.elim (hn _ (he ▸ ho))
  · exact he

theorem transition_boundary_nonstationary (i : Fin (actualMixedCycle C ha).length)
    (j : Fin C.actualBoundary.size) (hf : cycleFace C ha i=boundaryFace C j) :
    innerWord C ha i≠innerWord C ha
      (finRotate (actualMixedCycle C ha).length i) := by
  let K := actualMixedCycle C ha
  let e := K.vertex i
  let d := K.vertex (finRotate K.length i)
  have hm := (system C).transitionFace_incident K i
  have he := (mem_incident C (cycleFace C ha i) e).mp hm.1
  have hd := (mem_incident C (cycleFace C ha i) d).mp hm.2
  rw [hf] at he hd
  have ho₀ := boundaryFace_owner C j e.property.1 he.1
  have ho₁ := boundaryFace_owner C j d.property.1 hd.1
  intro hi
  have hinner : e.val.2=d.val.2 := by
    rw [← innerWord_spec C ha i,← innerWord_spec C ha (finRotate K.length i),hi]
  have hedge : e=d := Subtype.ext (Prod.ext (ho₀.trans ho₁.symm) hinner)
  exact (system C).transition_vertices_ne K i hedge

theorem inner_steps (i : Fin (actualMixedCycle C ha).length) :
    innerWord C ha i=innerWord C ha (finRotate (actualMixedCycle C ha).length i) ∨
    innerWord C ha (finRotate (actualMixedCycle C ha).length i)=
      finRotate C.actualBoundary.size (innerWord C ha i) ∨
    innerWord C ha i=finRotate C.actualBoundary.size
      (innerWord C ha (finRotate (actualMixedCycle C ha).length i)) := by
  by_cases he : innerWord C ha i=innerWord C ha (finRotate (actualMixedCycle C ha).length i)
  · exact Or.inl he
  · obtain ⟨j,_hf,hj⟩ := transition_nonstationary C ha i he
    rcases Sym2.eq_iff.mp hj with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
    · exact Or.inr (Or.inl (by rw [h₀,h₁]))
    · exact Or.inr (Or.inr (by rw [h₀,h₁]))

theorem inner_steps_unique (i j : Fin (actualMixedCycle C ha).length)
    (hi : innerWord C ha i≠innerWord C ha (finRotate (actualMixedCycle C ha).length i))
    (hj : innerWord C ha j≠innerWord C ha (finRotate (actualMixedCycle C ha).length j))
    (he : s(innerWord C ha i,innerWord C ha (finRotate (actualMixedCycle C ha).length i))=
      s(innerWord C ha j,innerWord C ha (finRotate (actualMixedCycle C ha).length j))) : i=j := by
  obtain ⟨a,hfa,hpairA⟩ := transition_nonstationary C ha i hi
  obtain ⟨b,hfb,hpairB⟩ := transition_nonstationary C ha j hj
  have hab : a=b := DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.pair_index_injective C.actualBoundary.size_ge_three
    (hpairA.symm.trans (he.trans hpairB))
  exact cycleFace_injective C ha (hfa.trans (by rw [hab]; exact hfb.symm))

theorem inner_steps_cover (j : Fin C.actualBoundary.size) :
    ∃ i : Fin (actualMixedCycle C ha).length,
      s(innerWord C ha i,innerWord C ha (finRotate (actualMixedCycle C ha).length i))=
        s(j,finRotate C.actualBoundary.size j) := by
  obtain ⟨i,hf⟩ := cycleFace_surjective C ha (boundaryFace C j)
  obtain ⟨q,hq,hpair⟩ := transition_nonstationary C ha i
    (transition_boundary_nonstationary C ha i j hf)
  have he : q=j := boundaryFace_injective C (hq.symm.trans hf)
  exact ⟨i,by simpa only [he] using hpair⟩

/-- One common direction for the complete original shell projection. Zero
OOI steps are retained, so consecutive repeated supports are not contracted. -/
theorem inner_orientation :
    (∀ i,innerWord C ha i=innerWord C ha (finRotate (actualMixedCycle C ha).length i) ∨
      innerWord C ha (finRotate (actualMixedCycle C ha).length i)=
        finRotate C.actualBoundary.size (innerWord C ha i)) ∨
    (∀ i,innerWord C ha i=innerWord C ha (finRotate (actualMixedCycle C ha).length i) ∨
      innerWord C ha i=finRotate C.actualBoundary.size
        (innerWord C ha (finRotate (actualMixedCycle C ha).length i))) :=
  cyclic_word_ring_orientation C.actualBoundary.size_ge_three (innerWord C ha)
    (inner_steps C ha) (inner_steps_unique C ha) (inner_steps_cover C ha)

end
end DiskCovering.N27.Lower.Residual.MixedIncidence

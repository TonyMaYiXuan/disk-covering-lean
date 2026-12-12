module

public import DiskCovering.N27.Lower.Residual.MixedOuterOrder
public import DiskCovering.N27.Lower.Geometry.Bundle00

@[expose] public section

/-!
# Every edge of the actual active-owner circle has one original OOI face

The active circle is the ordered subset of original owners incident to
an actual OI edge.  The complete mixed cycle supplies every active circle
edge exactly once.  Its corresponding face has the two original owners
and one original shell vertex.  Together with all original OII faces,
these faces exhaust the mixed actual complex, without repetitions.
-/
namespace DiskCovering.N27.Lower.Residual.MixedIncidence
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi Classification.ActualFaceGeometry DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} (C : ActualCompetitor R)

theorem active_card_ge_three (hcount : 6≤(DiskCovering.N27.Lower.Residual.OwnerArcFilling.supporters C).card) :
    3≤(active C).card := by
  have h := supporters_card_le_active C
  omega

theorem inner_stays_of_outer_changes (ha : C.outsideBlock.card=0)
    (i : Fin (actualMixedCycle C ha).length)
    (hi : outerWord C ha i≠outerWord C ha
      (finRotate (actualMixedCycle C ha).length i)) :
    innerWord C ha i=innerWord C ha (finRotate (actualMixedCycle C ha).length i) := by
  by_contra hn
  obtain ⟨j,hf,_⟩ := transition_nonstationary C ha i hn
  let K := actualMixedCycle C ha
  have hm := (system C).transitionFace_incident K i
  have he := (mem_incident C (cycleFace C ha i) (K.vertex i)).mp hm.1
  have hd := (mem_incident C (cycleFace C ha i)
    (K.vertex (finRotate K.length i))).mp hm.2
  rw [hf] at he hd
  have ho₀ := boundaryFace_owner C j (K.vertex i).property.1 he.1
  have ho₁ := boundaryFace_owner C j (K.vertex (finRotate K.length i)).property.1 hd.1
  apply hi
  apply (activeOrder C).injective
  apply C.ownerCycle.owner_injective
  rw [outerWord_spec,outerWord_spec]
  exact ho₀.trans ho₁.symm

theorem transition_changes (ha : C.outsideBlock.card=0)
    (i : Fin (actualMixedCycle C ha).length) :
    outerWord C ha i≠outerWord C ha (finRotate (actualMixedCycle C ha).length i) ∨
    innerWord C ha i≠innerWord C ha (finRotate (actualMixedCycle C ha).length i) := by
  by_contra hn
  push Not at hn
  let K := actualMixedCycle C ha
  have ho := congrArg (fun a => C.ownerCycle.owner (activeOrder C a)) hn.1
  have hv := congrArg C.actualBoundary.vertex hn.2
  rw [outerWord_spec,outerWord_spec] at ho
  rw [innerWord_spec,innerWord_spec] at hv
  exact (system C).transition_vertices_ne K i (Subtype.ext (Prod.ext ho hv))

variable (ha : C.outsideBlock.card=0)
variable (hB : C.ownerCycle.count≤17) (hcount : 6≤(DiskCovering.N27.Lower.Residual.OwnerArcFilling.supporters C).card)
include ha hB hcount

theorem outer_steps_cover (a : Fin (active C).card) :
    ∃ i : Fin (actualMixedCycle C ha).length,
      s(outerWord C ha i,outerWord C ha (finRotate (actualMixedCycle C ha).length i))=
        s(a,finRotate (active C).card a) :=
  cyclic_word_ring_cover (active_card_ge_three C hcount) (outerWord C ha)
    (outerWord_surjective C ha) (outer_steps C ha hB hcount)
    (outer_steps_unique C ha hB hcount) a

def outerPosition (a : Fin (active C).card) : Fin (actualMixedCycle C ha).length :=
  Classical.choose (outer_steps_cover C ha hB hcount a)

theorem outerPosition_pair (a : Fin (active C).card) :
    s(outerWord C ha (outerPosition C ha hB hcount a),
      outerWord C ha (finRotate (actualMixedCycle C ha).length
        (outerPosition C ha hB hcount a)))=s(a,finRotate (active C).card a) :=
  Classical.choose_spec (outer_steps_cover C ha hB hcount a)

theorem outerPosition_nonstationary (a : Fin (active C).card) :
    outerWord C ha (outerPosition C ha hB hcount a)≠
      outerWord C ha (finRotate (actualMixedCycle C ha).length
        (outerPosition C ha hB hcount a)) := by
  intro he
  have hp := outerPosition_pair C ha hB hcount a
  rw [he] at hp
  rcases Sym2.eq_iff.mp hp with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
  · exact DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by have := active_card_ge_three C hcount; omega) a
      (h₁.symm.trans h₀)
  · exact DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by have := active_card_ge_three C hcount; omega) a
      (h₀.symm.trans h₁)

def outerFace (a : Fin (active C).card) : Face C :=
  cycleFace C ha (outerPosition C ha hB hcount a)

def outerShell (a : Fin (active C).card) : Fin C.actualBoundary.size :=
  innerWord C ha (outerPosition C ha hB hcount a)

theorem outerFace_vertices (a : Fin (active C).card) :
    (outerFace C ha hB hcount a).val.val=
      {C.ownerCycle.owner (activeOrder C a),
       C.ownerCycle.owner (activeOrder C (finRotate (active C).card a)),
       C.actualBoundary.vertex (outerShell C ha hB hcount a)} := by
  let K := actualMixedCycle C ha
  let p := outerPosition C ha hB hcount a
  let f := outerFace C ha hB hcount a
  have hm := (system C).transitionFace_incident K p
  have he := (mem_incident C f (K.vertex p)).mp hm.1
  have hd := (mem_incident C f (K.vertex (finRotate K.length p))).mp hm.2
  have hp := outerPosition_pair C ha hB hcount a
  have hoa : C.ownerCycle.owner (activeOrder C a)∈f.val.val := by
    rcases Sym2.eq_iff.mp hp with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
    · rw [← h₀,outerWord_spec]; exact he.1
    · rw [← h₁,outerWord_spec]; exact hd.1
  have hob : C.ownerCycle.owner (activeOrder C (finRotate (active C).card a))∈f.val.val := by
    rcases Sym2.eq_iff.mp hp with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
    · rw [← h₁,outerWord_spec]; exact hd.1
    · rw [← h₀,outerWord_spec]; exact he.1
  have hv : C.actualBoundary.vertex (outerShell C ha hB hcount a)∈f.val.val := by
    rw [outerShell,innerWord_spec]
    exact he.2
  have haO : C.ownerCycle.owner (activeOrder C a)∈C.owners :=
    (C.ownerCycle_exact _).mpr ⟨_,rfl⟩
  have hbO : C.ownerCycle.owner (activeOrder C (finRotate (active C).card a))∈C.owners :=
    (C.ownerCycle_exact _).mpr ⟨_,rfl⟩
  have hvO : C.actualBoundary.vertex (outerShell C ha hB hcount a)∉C.owners :=
    DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp
      (C.block_subset_nonowners (Finset.mem_inter.mp (C.actualBoundary.vertex_mem _)).1)
  have hab : C.ownerCycle.owner (activeOrder C a)≠
      C.ownerCycle.owner (activeOrder C (finRotate (active C).card a)) := by
    intro heq
    have hidx := (activeOrder C).injective (C.ownerCycle.owner_injective heq)
    exact DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by have := active_card_ge_three C hcount; omega) a hidx.symm
  exact f.val.eq_three_members hab (fun h => hvO (h ▸ haO))
    (fun h => hvO (h ▸ hbO)) hoa hob hv

theorem outerFace_injective : Function.Injective (outerFace C ha hB hcount) := by
  intro a b he
  have hp := cycleFace_injective C ha he
  apply DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.pair_index_injective (active_card_ge_three C hcount)
  dsimp only
  rw [← outerPosition_pair C ha hB hcount a,← outerPosition_pair C ha hB hcount b,hp]

theorem outerFace_ne_boundaryFace (a : Fin (active C).card) (j : Fin C.actualBoundary.size) :
    outerFace C ha hB hcount a≠boundaryFace C j := by
  intro he
  have hoa : C.ownerCycle.owner (activeOrder C a)∈(boundaryFace C j).val.val := by
    rw [← he,outerFace_vertices]; simp
  have hob : C.ownerCycle.owner (activeOrder C (finRotate (active C).card a))∈
      (boundaryFace C j).val.val := by rw [← he,outerFace_vertices]; simp
  have h₀ := boundaryFace_owner C j ((C.ownerCycle_exact _).mpr ⟨_,rfl⟩) hoa
  have h₁ := boundaryFace_owner C j ((C.ownerCycle_exact _).mpr ⟨_,rfl⟩) hob
  have hidx := (activeOrder C).injective (C.ownerCycle.owner_injective (h₀.trans h₁.symm))
  exact DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by have := active_card_ge_three C hcount; omega) a hidx.symm

theorem face_is_outer_or_boundary (f : Face C) :
    (∃ a,outerFace C ha hB hcount a=f) ∨ (∃ j,boundaryFace C j=f) := by
  obtain ⟨p,rfl⟩ := cycleFace_surjective C ha f
  rcases transition_changes C ha p with hp|hp
  · have hex : ∃ a,s(outerWord C ha p,
        outerWord C ha (finRotate (actualMixedCycle C ha).length p))=
          s(a,finRotate (active C).card a) := by
      rcases outer_steps C ha hB hcount p with hs|hs|hs
      · exact False.elim (hp hs)
      · exact ⟨outerWord C ha p,by rw [hs]⟩
      · refine ⟨outerWord C ha (finRotate (actualMixedCycle C ha).length p),?_⟩
        rw [hs,Sym2.eq_swap]
    obtain ⟨a,haP⟩ := hex
    left
    refine ⟨a,?_⟩
    have he := outer_steps_unique C ha hB hcount (outerPosition C ha hB hcount a) p
      (outerPosition_nonstationary C ha hB hcount a) hp
      ((outerPosition_pair C ha hB hcount a).trans haP.symm)
    exact congrArg (cycleFace C ha) he
  · obtain ⟨j,hf,_⟩ := transition_nonstationary C ha p hp
    exact Or.inr ⟨j,hf.symm⟩

def mixedFaceMap : Fin (active C).card ⊕ Fin C.actualBoundary.size → Face C :=
  Sum.elim (outerFace C ha hB hcount) (boundaryFace C)

theorem mixedFaceMap_bijective : Function.Bijective (mixedFaceMap C ha hB hcount) := by
  constructor
  · intro x y hxy
    rcases x with a|a <;> rcases y with b|b
    · exact congrArg Sum.inl (outerFace_injective C ha hB hcount hxy)
    · exact False.elim (outerFace_ne_boundaryFace C ha hB hcount a b hxy)
    · exact False.elim (outerFace_ne_boundaryFace C ha hB hcount b a hxy.symm)
    · exact congrArg Sum.inr (boundaryFace_injective C hxy)
  · intro f
    rcases face_is_outer_or_boundary C ha hB hcount f with ⟨a,ha⟩|⟨j,hj⟩
    · exact ⟨Sum.inl a,ha⟩
    · exact ⟨Sum.inr j,hj⟩

def mixedFaceEquiv : (Fin (active C).card ⊕ Fin C.actualBoundary.size) ≃ Face C :=
  Equiv.ofBijective (mixedFaceMap C ha hB hcount) (mixedFaceMap_bijective C ha hB hcount)

/-- This is an exact equality of sums over every original mixed face. -/
theorem sum_mixed_faces {A : Type*} [AddCommMonoid A] (w : Face C → A) :
    (∑ f : Face C,w f)=
      (∑ a : Fin (active C).card,w (outerFace C ha hB hcount a))+
      ∑ j : Fin C.actualBoundary.size,w (boundaryFace C j) := by
  rw [← Equiv.sum_comp (mixedFaceEquiv C ha hB hcount) w,Fintype.sum_sum_type]
  rfl


end
end DiskCovering.N27.Lower.Residual.MixedIncidence

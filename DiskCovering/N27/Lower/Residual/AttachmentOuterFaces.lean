module

public import DiskCovering.N27.Lower.Residual.AttachmentOuterOrder
public import DiskCovering.N27.Lower.Residual.MixedOuterBoundary
public import DiskCovering.N27.Lower.Geometry.Bundle00

@[expose] public section

/-! Every active-owner edge in the main component has one actual OOI
face.  Its third physical label is retained: it is either a shell vertex
or the unique outside label.  Collapsing that outside label to its one
possible shell root is used only for a color equation.  The two silent
OX/OS transitions have zero projected incidence in F₂, so the same pure
collarBoundaryCheck recovers the projected shell color. -/
namespace DiskCovering.N27.Lower.Residual.AttachmentBoundary
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi Classification.ActualFaceGeometry DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} (C : ActualCompetitor R) (ha : C.outsideBlock.card=1)
variable (hB : C.ownerCycle.count≤17) (hcount : 6≤(DiskCovering.N27.Lower.Residual.OwnerArcFilling.supporters C).card)

section
include ha hcount

theorem active_card_ge_three : 3≤(active C).card := by
  have h := supporters_card_le_active C ha
  omega

end

section
include ha hB hcount

theorem outer_steps_cover (a : Fin (active C).card) :
    ∃ i : Fin (cycle C).length,
      s(outerWord C i,outerWord C (finRotate (cycle C).length i))=
        s(a,finRotate (active C).card a) :=
  cyclic_word_ring_cover (active_card_ge_three C ha hcount) (outerWord C)
    (outerWord_surjective C) (outer_steps C ha hB hcount) (outer_steps_unique C ha hB hcount) a

end

def outerPosition (a : Fin (active C).card) : Fin (cycle C).length :=
  (outer_steps_cover C ha hB hcount a).choose

theorem outerPosition_pair (a : Fin (active C).card) :
    s(outerWord C (outerPosition C ha hB hcount a),
      outerWord C (finRotate (cycle C).length (outerPosition C ha hB hcount a)))=
      s(a,finRotate (active C).card a) := (outer_steps_cover C ha hB hcount a).choose_spec

theorem outerPosition_nonstationary (a : Fin (active C).card) :
    outerWord C (outerPosition C ha hB hcount a)≠
      outerWord C (finRotate (cycle C).length (outerPosition C ha hB hcount a)) := by
  intro he
  have hp := outerPosition_pair C ha hB hcount a
  rw [he] at hp
  rcases Sym2.eq_iff.mp hp with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
  · exact DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by have := active_card_ge_three C ha hcount;omega) a
      (h₁.symm.trans h₀)
  · exact DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by have := active_card_ge_three C ha hcount;omega) a
      (h₀.symm.trans h₁)

theorem outer_changes_inner_label_eq (i : Fin (cycle C).length)
    (hi : outerWord C i≠outerWord C (finRotate (cycle C).length i)) :
    ((cycle C).vertex i).val.val.2=
      ((cycle C).vertex (finRotate (cycle C).length i)).val.val.2 := by
  let K := cycle C
  let e := (K.vertex i).val
  let d := (K.vertex (finRotate K.length i)).val
  let f := (cycleFace C i).val
  have hm := transition_incident C i
  have he := (DiskCovering.N27.Lower.Residual.MixedIncidence.mem_incident C f e).mp hm.1
  have hd := (DiskCovering.N27.Lower.Residual.MixedIncidence.mem_incident C f d).mp hm.2
  have hoo : e.val.1≠d.val.1 := by
    intro h
    apply hi
    apply (activeOrder C).injective
    apply C.ownerCycle.owner_injective
    simpa only [outerWord_spec] using h
  have hdi : d.val.1≠e.val.2 := fun h => e.property.2.1 (h ▸ d.property.1)
  have hf := f.val.eq_three_members hoo e.property.2.2.1 hdi he.1 hd.1 he.2
  rw [hf] at hd
  have hmem := hd.2
  simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
  rcases hmem with h|h|h
  · exact False.elim (d.property.2.1 (h.symm ▸ e.property.1))
  · exact False.elim (d.property.2.1 (h.symm ▸ d.property.1))
  · exact h.symm

theorem inner_stays_of_outer_changes (i : Fin (cycle C).length)
    (hi : outerWord C i≠outerWord C (finRotate (cycle C).length i)) :
    innerWord C ha i=innerWord C ha (finRotate (cycle C).length i) :=
  innerIndex_eq_of_label C ha _ _ (outer_changes_inner_label_eq C i hi)

def outerFace (a : Fin (active C).card) : Face C := cycleFace C (outerPosition C ha hB hcount a)
def outerSite (a : Fin (active C).card) : Fin C.siteCount :=
  ((cycle C).vertex (outerPosition C ha hB hcount a)).val.val.2
def outerShell (a : Fin (active C).card) : Fin C.actualBoundary.size :=
  innerWord C ha (outerPosition C ha hB hcount a)

theorem outerSite_nonowner (a : Fin (active C).card) : outerSite C ha hB hcount a∉C.owners :=
  ((cycle C).vertex (outerPosition C ha hB hcount a)).val.property.2.1

theorem outerFace_vertices (a : Fin (active C).card) :
    (outerFace C ha hB hcount a).val.val.val=
      {C.ownerCycle.owner (activeOrder C a),
        C.ownerCycle.owner (activeOrder C (finRotate (active C).card a)),
        outerSite C ha hB hcount a} := by
  let p := outerPosition C ha hB hcount a
  let f := outerFace C ha hB hcount a
  have hm := transition_incident C p
  have he := (DiskCovering.N27.Lower.Residual.MixedIncidence.mem_incident C f.val ((cycle C).vertex p).val).mp hm.1
  have hd := (DiskCovering.N27.Lower.Residual.MixedIncidence.mem_incident C f.val
    ((cycle C).vertex (finRotate (cycle C).length p)).val).mp hm.2
  have hp := outerPosition_pair C ha hB hcount a
  have hoa : C.ownerCycle.owner (activeOrder C a)∈f.val.val.val := by
    rcases Sym2.eq_iff.mp hp with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
    · rw [← h₀,outerWord_spec];exact he.1
    · rw [← h₁,outerWord_spec];exact hd.1
  have hob : C.ownerCycle.owner (activeOrder C (finRotate (active C).card a))∈f.val.val.val := by
    rcases Sym2.eq_iff.mp hp with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
    · rw [← h₁,outerWord_spec];exact hd.1
    · rw [← h₀,outerWord_spec];exact he.1
  have hv : outerSite C ha hB hcount a∈f.val.val.val := he.2
  have haO : C.ownerCycle.owner (activeOrder C a)∈C.owners := (C.ownerCycle_exact _).mpr ⟨_,rfl⟩
  have hbO : C.ownerCycle.owner (activeOrder C (finRotate (active C).card a))∈C.owners :=
    (C.ownerCycle_exact _).mpr ⟨_,rfl⟩
  have hab : C.ownerCycle.owner (activeOrder C a)≠
      C.ownerCycle.owner (activeOrder C (finRotate (active C).card a)) := by
    intro h
    exact DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by have := active_card_ge_three C ha hcount;omega) a
      ((activeOrder C).injective (C.ownerCycle.owner_injective h)).symm
  exact f.val.val.eq_three_members hab
    (fun h => outerSite_nonowner C ha hB hcount a (h ▸ haO))
    (fun h => outerSite_nonowner C ha hB hcount a (h ▸ hbO)) hoa hob hv

theorem outerFace_injective : Function.Injective (outerFace C ha hB hcount) := by
  intro a b he
  have hp := cycleFace_injective C he
  apply DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.pair_index_injective (active_card_ge_three C ha hcount)
  dsimp only
  rw [← outerPosition_pair C ha hB hcount a,← outerPosition_pair C ha hB hcount b,hp]

theorem outerFace_ne_boundaryFace (a : Fin (active C).card) (j : Fin C.actualBoundary.size) :
    outerFace C ha hB hcount a≠boundaryFace C ha j := by
  intro he
  have hoa : C.ownerCycle.owner (activeOrder C a)∈(DiskCovering.N27.Lower.Residual.MixedIncidence.boundaryFace C j).val.val := by
    change _∈(boundaryFace C ha j).val.val.val
    rw [← he,outerFace_vertices];simp
  have hob : C.ownerCycle.owner (activeOrder C (finRotate (active C).card a))∈
      (DiskCovering.N27.Lower.Residual.MixedIncidence.boundaryFace C j).val.val := by
    change _∈(boundaryFace C ha j).val.val.val
    rw [← he,outerFace_vertices];simp
  have h₀ := DiskCovering.N27.Lower.Residual.MixedIncidence.boundaryFace_owner C j ((C.ownerCycle_exact _).mpr ⟨_,rfl⟩) hoa
  have h₁ := DiskCovering.N27.Lower.Residual.MixedIncidence.boundaryFace_owner C j ((C.ownerCycle_exact _).mpr ⟨_,rfl⟩) hob
  exact DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by have := active_card_ge_three C ha hcount;omega) a
    ((activeOrder C).injective (C.ownerCycle.owner_injective (h₀.trans h₁.symm))).symm

def supportEdge (j : Fin C.actualBoundary.size) : Edge C := by
  let e := DiskCovering.N27.Lower.Residual.MixedIncidence.supportEdge C j
  refine ⟨e,⟨boundaryFace C ha j,?_⟩⟩
  apply (DiskCovering.N27.Lower.Residual.MixedIncidence.mem_incident C _ e).mpr
  change C.actualBoundary.support j∈(C.actualBoundary.outsideFace j).val ∧
    C.actualBoundary.vertex j∈(C.actualBoundary.outsideFace j).val
  rw [C.actualBoundary.outside_vertices]
  simp

def supportActive (j : Fin C.actualBoundary.size) : Fin (active C).card := activeIndex C (supportEdge C ha j)

theorem supportActive_site (j : Fin C.actualBoundary.size) :
    C.ownerCycle.owner (activeOrder C (supportActive C ha j))=C.actualBoundary.support j :=
  activeIndex_site C (supportEdge C ha j)

def projectedWeight (f : Face C) (a : Fin (active C).card) (j : Fin C.actualBoundary.size) : ZMod 2 :=
  ∑ e∈(system C).incident f,
    if activeIndex C e=a ∧ innerIndex C ha e.val=j then 1 else 0

theorem weight_cycle (i : Fin (cycle C).length) (a : Fin (active C).card)
    (j : Fin C.actualBoundary.size) :
    projectedWeight C ha (cycleFace C i) a j=
      (if outerWord C i=a ∧ innerWord C ha i=j then 1 else 0)+
      (if outerWord C (finRotate (cycle C).length i)=a ∧
        innerWord C ha (finRotate (cycle C).length i)=j then 1 else 0) := by
  have hp := (system C).transitionFace_edges (cycle C) i
  have hn := (system C).transition_vertices_ne (cycle C) i
  unfold projectedWeight
  change (∑ e∈(system C).incident ((system C).transitionFace (cycle C) i),
    if activeIndex C e=a ∧ innerIndex C ha e.val=j then (1 : ZMod 2) else 0)=_
  rw [hp,Finset.sum_pair hn]
  dsimp only [outerWord,innerWord]
  refine congr (congrArg (fun x y : ZMod 2 => x + y) ?_) ?_ <;>
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

theorem weight_sum_zero (a : Fin (active C).card) (j : Fin C.actualBoundary.size) :
    (∑ f : Face C,projectedWeight C ha f a j)=0 := by
  rw [← Equiv.sum_comp (cycleFace C) (fun f => projectedWeight C ha f a j)]
  have hwc (i : Fin (cycle C).length) := weight_cycle C ha i a j
  change (∑ i : Fin (cycle C).length,projectedWeight C ha (cycleFace C i) a j)=0
  simp_rw [hwc]
  rw [Finset.sum_add_distrib]
  have hnext := Equiv.sum_comp (finRotate (cycle C).length)
    (fun i => if outerWord C i=a ∧ innerWord C ha i=j then (1 : ZMod 2) else 0)
  rw [hnext]
  have htwo : ∀ z : ZMod 2,z+z=0 := by decide
  exact htwo _

private theorem zmod2_pair_or {P Q S : Prop} [Decidable P] [Decidable Q] [Decidable S]
    (hPQ : ¬(P ∧ Q)) (hS : S ↔ P ∨ Q) :
    (if P then (1 : ZMod 2) else 0) + (if Q then 1 else 0) = if S then 1 else 0 := by
  by_cases hP : P
  · have hQ : ¬Q := fun hq => hPQ ⟨hP, hq⟩
    rw [ite_eq_left hP, ite_eq_right hQ, ite_eq_left (hS.mpr (Or.inl hP)), add_zero]
  · by_cases hQ : Q
    · rw [ite_eq_right hP, ite_eq_left hQ, ite_eq_left (hS.mpr (Or.inr hQ)), zero_add]
    · rw [ite_eq_right hP, ite_eq_right hQ, ite_eq_right (fun hs => (hS.mp hs).elim hP hQ), add_zero]

theorem weight_outer (i a : Fin (active C).card) (j : Fin C.actualBoundary.size) :
    projectedWeight C ha (outerFace C ha hB hcount i) a j=
      if (i=a ∨ finRotate (active C).card i=a) ∧ outerShell C ha hB hcount i=j then 1 else 0 := by
  let p := outerPosition C ha hB hcount i
  have hi := inner_stays_of_outer_changes C ha p (outerPosition_nonstationary C ha hB hcount i)
  have hp := outerPosition_pair C ha hB hcount i
  have hn : i≠finRotate (active C).card i :=
    (DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by have := active_card_ge_three C ha hcount;omega) i).symm
  change projectedWeight C ha (cycleFace C p) a j=_
  rw [weight_cycle C ha p a j,← hi]
  change _=if (i=a ∨ finRotate (active C).card i=a) ∧ innerWord C ha p=j then 1 else 0
  have hdisj : ¬((i=a ∧ innerWord C ha p=j) ∧
      (finRotate (active C).card i=a ∧ innerWord C ha p=j)) :=
    fun ⟨h₁,h₂⟩ => hn (h₁.1.trans h₂.1.symm)
  have heqv : ((i=a ∨ finRotate (active C).card i=a) ∧ innerWord C ha p=j) ↔
      (i=a ∧ innerWord C ha p=j) ∨ (finRotate (active C).card i=a ∧ innerWord C ha p=j) :=
    ⟨fun ⟨h,hp⟩ => h.elim (fun ha => Or.inl ⟨ha,hp⟩) (fun hb => Or.inr ⟨hb,hp⟩),
      fun h => h.elim (fun ⟨ha,hp⟩ => ⟨Or.inl ha,hp⟩) (fun ⟨hb,hp⟩ => ⟨Or.inr hb,hp⟩)⟩
  rcases Sym2.eq_iff.mp hp with ⟨h₀,h₁⟩|⟨h₀,h₁⟩ <;> rw [h₀,h₁]
  · exact zmod2_pair_or hdisj heqv
  · rw [add_comm]
    exact zmod2_pair_or hdisj heqv

theorem weight_boundary (q : Fin C.actualBoundary.size)
    (a : Fin (active C).card) (j : Fin C.actualBoundary.size) :
    projectedWeight C ha (boundaryFace C ha q) a j=
      if (q=j ∨ finRotate C.actualBoundary.size q=j) ∧ supportActive C ha q=a then 1 else 0 := by
  have hsurj : ∃ p : Fin (cycle C).length, cycleFace C p=boundaryFace C ha q :=
    cycleFace_surjective C (boundaryFace C ha q)
  obtain ⟨p,hp⟩ := hsurj
  have hm := transition_incident C p
  have he := (DiskCovering.N27.Lower.Residual.MixedIncidence.mem_incident C (cycleFace C p).val _).mp hm.1
  have hd := (DiskCovering.N27.Lower.Residual.MixedIncidence.mem_incident C (cycleFace C p).val _).mp hm.2
  rw [hp] at he hd
  have ho₀ := DiskCovering.N27.Lower.Residual.MixedIncidence.boundaryFace_owner C q ((cycle C).vertex p).val.property.1 he.1
  have ho₁ := DiskCovering.N27.Lower.Residual.MixedIncidence.boundaryFace_owner C q
    ((cycle C).vertex (finRotate (cycle C).length p)).val.property.1 hd.1
  have o₀ : outerWord C p=supportActive C ha q := by
    apply (activeOrder C).injective
    apply C.ownerCycle.owner_injective
    rw [outerWord_spec,supportActive_site]
    exact ho₀
  have o₁ : outerWord C (finRotate (cycle C).length p)=supportActive C ha q := by
    apply (activeOrder C).injective
    apply C.ownerCycle.owner_injective
    rw [outerWord_spec,supportActive_site]
    exact ho₁
  obtain ⟨q',hf,hpair⟩ := transition_nonstationary C ha p
    (transition_boundary_nonstationary C ha p q hp)
  have hq : q'=q := boundaryFace_injective C ha (hf.symm.trans hp)
  rw [hq] at hpair
  rw [← hp,weight_cycle C ha p a j,o₀,o₁]
  have hn : q≠finRotate C.actualBoundary.size q :=
    (DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by have := C.actualBoundary.size_ge_three;omega) q).symm
  have hdisj : ¬((supportActive C ha q=a ∧ q=j) ∧
      (supportActive C ha q=a ∧ finRotate C.actualBoundary.size q=j)) :=
    fun ⟨h₁,h₂⟩ => hn (h₁.2.trans h₂.2.symm)
  have heqv : ((q=j ∨ finRotate C.actualBoundary.size q=j) ∧ supportActive C ha q=a) ↔
      (supportActive C ha q=a ∧ q=j) ∨
      (supportActive C ha q=a ∧ finRotate C.actualBoundary.size q=j) :=
    ⟨fun ⟨h,hs⟩ => h.elim (fun hq => Or.inl ⟨hs,hq⟩) (fun hr => Or.inr ⟨hs,hr⟩),
      fun h => h.elim (fun ⟨hs,hq⟩ => ⟨Or.inl hq,hs⟩) (fun ⟨hs,hr⟩ => ⟨Or.inr hr,hs⟩)⟩
  rcases Sym2.eq_iff.mp hpair with ⟨h₀,h₁⟩|⟨h₀,h₁⟩ <;> rw [h₀,h₁]
  · exact zmod2_pair_or hdisj heqv
  · rw [add_comm]
    exact zmod2_pair_or hdisj heqv

def visibleFaceMap : Fin (active C).card ⊕ Fin C.actualBoundary.size → Face C :=
  Sum.elim (outerFace C ha hB hcount) (boundaryFace C ha)

theorem visibleFaceMap_injective : Function.Injective (visibleFaceMap C ha hB hcount) := by
  intro x y hxy
  rcases x with a|a <;> rcases y with b|b
  · exact congrArg Sum.inl (outerFace_injective C ha hB hcount hxy)
  · exact False.elim (outerFace_ne_boundaryFace C ha hB hcount a b hxy)
  · exact False.elim (outerFace_ne_boundaryFace C ha hB hcount b a hxy.symm)
  · exact congrArg Sum.inr (boundaryFace_injective C ha hxy)

theorem invisible_weight_zero (f : Face C)
    (hf : f∉Finset.univ.image (visibleFaceMap C ha hB hcount))
    (a : Fin (active C).card) (j : Fin C.actualBoundary.size) : projectedWeight C ha f a j=0 := by
  have hsurj : ∃ p : Fin (cycle C).length, cycleFace C p=f := cycleFace_surjective C f
  obtain ⟨p,rfl⟩ := hsurj
  have ho : outerWord C p=outerWord C (finRotate (cycle C).length p) := by
    by_contra hn
    have hex : ∃ i,s(outerWord C p,outerWord C (finRotate (cycle C).length p))=
        s(i,finRotate (active C).card i) := by
      rcases outer_steps C ha hB hcount p with h|h|h
      · exact False.elim (hn h)
      · exact ⟨outerWord C p,by rw [h]⟩
      · exact ⟨outerWord C (finRotate (cycle C).length p),by rw [h,Sym2.eq_swap]⟩
    obtain ⟨i,hi⟩ := hex
    have he := outer_steps_unique C ha hB hcount (outerPosition C ha hB hcount i) p
      (outerPosition_nonstationary C ha hB hcount i) hn
      ((outerPosition_pair C ha hB hcount i).trans hi.symm)
    exact hf (Finset.mem_image.mpr ⟨Sum.inl i,Finset.mem_univ _,congrArg (cycleFace C) he⟩)
  have hi : innerWord C ha p=innerWord C ha (finRotate (cycle C).length p) := by
    by_contra hn
    obtain ⟨q,hq,_⟩ := transition_nonstationary C ha p hn
    exact hf (Finset.mem_image.mpr ⟨Sum.inr q,Finset.mem_univ _,hq.symm⟩)
  rw [weight_cycle C ha p a j,← ho,← hi]
  have htwo : ∀ z : ZMod 2,z+z=0 := by decide
  exact htwo _

theorem actual_color_boundary (a : Fin (active C).card) (j : Fin C.actualBoundary.size) :
    colorBoundary (outerShell C ha hB hcount) a j=colorBoundary (supportActive C ha) j a := by
  have hs : (∑ f : Face C,projectedWeight C ha f a j)=
      ∑ x : Fin (active C).card ⊕ Fin C.actualBoundary.size,
        projectedWeight C ha (visibleFaceMap C ha hB hcount x) a j := by
    calc
      _ = ∑ f∈Finset.univ.image (visibleFaceMap C ha hB hcount),projectedWeight C ha f a j :=
        (Finset.sum_subset (Finset.subset_univ _)
          (fun f _ hf => invisible_weight_zero C ha hB hcount f hf a j)).symm
      _ = _ := Finset.sum_image (fun _ _ _ _ he => visibleFaceMap_injective C ha hB hcount he)
  have hz := weight_sum_zero C ha a j
  rw [hs,Fintype.sum_sum_type] at hz
  change (∑ i : Fin (active C).card,projectedWeight C ha (outerFace C ha hB hcount i) a j)+
    (∑ q : Fin C.actualBoundary.size,projectedWeight C ha (boundaryFace C ha q) a j)=0 at hz
  simp_rw [weight_outer,weight_boundary] at hz
  rw [sum_pair_color (by have := active_card_ge_three C ha hcount;omega),
    sum_pair_color (by have := C.actualBoundary.size_ge_three;omega)] at hz
  exact color_eq_of_add_zero hz

include ha hB hcount

/-- Checked projected colors recover genuine original faces.  At an
attachment edge the third label remains X, and the color is its same
shell root.  No virtual fan face is presented as a distance witness. -/
theorem checked_outer_face (color : Fin (active C).card → Fin C.actualBoundary.size)
    (hc : collarBoundaryCheck (supportActive C ha) color=true) (a : Fin (active C).card) :
    ∃ f : C.Face,
      f.val={C.ownerCycle.owner (activeOrder C a),
        C.ownerCycle.owner (activeOrder C (finRotate (active C).card a)),
        C.actualBoundary.vertex (color a)} ∨
      (f.val={C.ownerCycle.owner (activeOrder C a),
        C.ownerCycle.owner (activeOrder C (finRotate (active C).card a)),outside C ha} ∧
        color a=outsideRoot C ha) := by
  have he := collarBoundaryCheck_sound (supportActive C ha) color (outerShell C ha hB hcount)
    hc (actual_color_boundary C ha hB hcount)
  refine ⟨(outerFace C ha hB hcount a).val.val,?_⟩
  by_cases hX : outerSite C ha hB hcount a=outside C ha
  · right
    refine ⟨by rw [outerFace_vertices,hX],?_⟩
    rw [he]
    exact innerIndex_outside C ha _ hX
  · left
    have hs := innerIndex_binding C ha
      ((cycle C).vertex (outerPosition C ha hB hcount a)).val hX
    rw [outerFace_vertices,he]
    exact congrArg (fun v => ({C.ownerCycle.owner (activeOrder C a),
      C.ownerCycle.owner (activeOrder C (finRotate (active C).card a)),v} :
        Finset (Fin C.siteCount))) hs.symm


end
end DiskCovering.N27.Lower.Residual.AttachmentBoundary

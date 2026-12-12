module

public import DiskCovering.N22.Lower.Classification.D1FanIntervals
public import DiskCovering.N22.Lower.Classification.LargeFanExclusion

@[expose] public section

/-!
Support identities in the actual forward fans.  A supported owner always
has a nonzero arrival fan.  If it were strictly inside another fan, their
last/common boundary edge would contradict actual boundary-face
uniqueness.  Thus only the two actual incident supports occur in a fan.
The positive arrivals enumerate the actual support owners bijectively,
so K=7 gives one and only one zero-step fan and one consecutive repeated
owner in the original C indexing.
-/

namespace DiskCovering.N22.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section

theorem cyclic_value_has_entry {n : ℕ} (hn : 0<n) {α : Type*} [DecidableEq α]
    (v : Fin n → α) (a : α) (ha : ∃ i,v i=a) (hother : ∃ i,v i≠a) :
    ∃ i,v i=a ∧ v ((finRotate n).symm i)≠a := by
  by_contra! hnone
  let S : Finset (Fin n) := Finset.univ.filter (fun i => v i=a)
  have hsub : S.image (finRotate n).symm⊆S := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hnone j (Finset.mem_filter.mp hj).2⟩
  have heq : S.image (finRotate n).symm=S := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injective _ (finRotate n).symm.injective]
  have hforward (i : Fin n) (hi : v i=a) : v (finRotate n i)=a := by
    have hiS : i∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    rw [← heq] at hiS
    obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp hiS
    have hji' : j=finRotate n i := by
      have h := congrArg (finRotate n) hji
      simpa only [Equiv.apply_symm_apply] using h
    simpa only [hji'] using (Finset.mem_filter.mp hj).2
  have hstep (i : Fin n) : (v i=a)=(v (finRotate n i)=a) := by
    apply propext
    constructor
    · exact hforward i
    · intro hi
      simpa only [Equiv.symm_apply_apply] using hnone (finRotate n i) hi
  have hconstant := constant_of_finRotate hn (fun i => v i=a) hstep
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hother
  exact hj ((hconstant j).symm ▸ (hconstant i ▸ hi))

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

theorem support_has_positive_arrival (hB : D.B=13) (hK : 2≤C.K)
    (o : Fin D.B) (ho : o∈C.supportOwners) :
    ∃ i,0<C.fanSteps i ∧ C.nextOwner i=o := by
  have hocc : ∃ i,C.nextOwner i=o := (C.mem_supportOwners o).mp ho
  have hother : ∃ i,C.nextOwner i≠o := by
    by_contra! hall
    have hsub : C.supportOwners⊆{o} := by
      intro p hp
      obtain ⟨i,hi⟩ := (C.mem_supportOwners p).mp hp
      exact Finset.mem_singleton.mpr (hi.symm.trans (hall i))
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hcard
    change 2≤C.supportOwners.card at hK
    omega
  obtain ⟨i,hi,hprev⟩ := cyclic_value_has_entry C.cycle.length_pos C.nextOwner o hocc hother
  refine ⟨i,?_,hi⟩
  by_contra hn
  have hz : C.fanSteps i=0 := by omega
  have heq := (D.ownerSteps_zero_iff (Or.inl hB) (C.previousOwner i) (C.nextOwner i)).mp hz
  exact hprev (heq.trans hi)

theorem positive_fan_last_step (hB : D.B=13) (i : Fin C.cycle.length)
    (hi : 0<C.fanSteps i) :
    D.boundary.next (D.ownerAdvance (C.previousOwner i) (C.fanSteps i-1))=C.nextOwner i := by
  rw [← D.ownerAdvance_succ]
  have h : C.fanSteps i-1+1=C.fanSteps i := by omega
  rw [h]
  exact D.ownerAdvance_steps (Or.inl hB) _ _

theorem positive_arrivals_injective (hB : D.B=13) (hk : C.cycle.length=8)
    (i j : Fin C.cycle.length) (hi : 0<C.fanSteps i) (hj : 0<C.fanSteps j)
    (howner : C.nextOwner i=C.nextOwner j) : i=j := by
  have hedge : D.ownerAdvance (C.previousOwner i) (C.fanSteps i-1)=
      D.ownerAdvance (C.previousOwner j) (C.fanSteps j-1) := by
    apply D.boundary.next_injective
    rw [C.positive_fan_last_step hB i hi,C.positive_fan_last_step hB j hj]
    exact howner
  exact C.thirteen_fan_step_owner_injective hB hk i j _ _ (by omega) (by omega) hedge

/-- The original support set has no member strictly inside an actual
forward owner fan. -/
theorem fan_interior_owner_not_support (hB : D.B=13) (hk : C.cycle.length=8)
    (hK : 2≤C.K) (i : Fin C.cycle.length) (t : ℕ)
    (ht0 : 0<t) (ht : t<C.fanSteps i) :
    D.ownerAdvance (C.previousOwner i) t∉C.supportOwners := by
  intro ho
  obtain ⟨j,hj,hend⟩ := C.support_has_positive_arrival hB hK _ ho
  have hedge : D.ownerAdvance (C.previousOwner j) (C.fanSteps j-1)=
      D.ownerAdvance (C.previousOwner i) (t-1) := by
    apply D.boundary.next_injective
    rw [C.positive_fan_last_step hB j hj,← D.ownerAdvance_succ]
    have ht' : t-1+1=t := by omega
    rw [ht']
    exact hend
  have hji := C.thirteen_fan_step_owner_injective hB hk j i _ _ (by omega) (by omega) hedge
  subst j
  exact D.ownerAdvance_ne_before_steps (Or.inl hB) (C.previousOwner i)
    (C.nextOwner i) ht hend.symm

theorem fan_support_only_endpoints (hB : D.B=13) (hk : C.cycle.length=8)
    (hK : 2≤C.K) (i : Fin C.cycle.length) (o : Fin D.B)
    (ho : o∈C.fanOwners i) (hs : o∈C.supportOwners) :
    o=C.previousOwner i ∨ o=C.nextOwner i := by
  obtain ⟨t,_,ht⟩ := Finset.mem_image.mp ho
  by_cases hz : t.val=0
  · left
    simpa only [hz,D.ownerAdvance_zero] using ht.symm
  by_cases he : t.val=C.fanSteps i
  · right
    have hcorrect := D.ownerAdvance_steps (Or.inl hB) (C.previousOwner i) (C.nextOwner i)
    change D.ownerAdvance (C.previousOwner i) (C.fanSteps i)=C.nextOwner i at hcorrect
    exact ht.symm.trans (by rw [he]; exact hcorrect)
  · have hlt : t.val<C.fanSteps i := by have h := t.isLt; omega
    exact False.elim (C.fan_interior_owner_not_support hB hk hK i t.val (by omega) hlt
      (ht.symm ▸ hs))

theorem thirteen_distinct_fanSteps_le_two
    (hB : D.B=13) (hk : C.cycle.length=8) (hK : C.K=8)
    (i : Fin C.cycle.length) : C.fanSteps i≤2 := by
  have hthree := C.thirteen_fanSteps_le_three hB hk i
  by_contra hn
  have hstep : C.fanSteps i=3 := by omega
  apply C.d1_four_owner_fan_impossible hB hk hK i (C.fanOwners i)
  · rw [C.fanOwners_card hB,hstep]
  · exact C.thirteen_actual_fan hB hk i
  · exact C.previousOwner_mem_fan i
  · exact C.nextOwner_mem_fan hB i
  · exact C.fan_support_only_endpoints hB hk (by omega) i

theorem thirteen_distinct_fanSteps_pos
    (hB : D.B=13) (hk : C.cycle.length=8) (hK : C.K=8)
    (i : Fin C.cycle.length) : 0<C.fanSteps i := by
  by_contra hn
  have hz : C.fanSteps i=0 := by omega
  have heq := (D.ownerSteps_zero_iff (Or.inl hB) (C.previousOwner i) (C.nextOwner i)).mp hz
  exact C.equal_count_incident_different (by omega) i heq

def positiveFanVertices : Finset (Fin C.cycle.length) :=
  Finset.univ.filter (fun i => 0<C.fanSteps i)

def zeroFanVertices : Finset (Fin C.cycle.length) :=
  Finset.univ\C.positiveFanVertices

theorem positiveFanVertices_card (hB : D.B=13) (hk : C.cycle.length=8)
    (hK : 2≤C.K) : C.positiveFanVertices.card=C.K := by
  have himage : C.positiveFanVertices.image C.nextOwner=C.supportOwners := by
    ext o
    constructor
    · intro ho
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ho
      exact (C.mem_supportOwners _).mpr ⟨i,rfl⟩
    · intro ho
      obtain ⟨i,hi,ho⟩ := C.support_has_positive_arrival hB hK o ho
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,ho⟩
  have hinj : Set.InjOn C.nextOwner C.positiveFanVertices := by
    intro i hi j hj heq
    exact C.positive_arrivals_injective hB hk i j (Finset.mem_filter.mp hi).2
      (Finset.mem_filter.mp hj).2 heq
  have h := Finset.card_image_of_injOn hinj
  rw [himage] at h
  exact h.symm

theorem mem_zeroFanVertices (i : Fin C.cycle.length) :
    i∈C.zeroFanVertices ↔ C.fanSteps i=0 := by
  simp [zeroFanVertices,positiveFanVertices]

theorem zeroFanVertices_card (hB : D.B=13) (hk : C.cycle.length=8)
    (hK : 2≤C.K) : C.zeroFanVertices.card=C.cycle.length-C.K := by
  rw [zeroFanVertices,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
    Fintype.card_fin,C.positiveFanVertices_card hB hk hK]

/-- K=7 supplies exactly one zero fan, hence the repeated owner is
consecutive in the original C labels. -/
theorem thirteen_repeated_owner_consecutive
    (hB : D.B=13) (hk : C.cycle.length=8) (hK : C.K=7) :
    ∃! i:Fin C.cycle.length,C.previousOwner i=C.nextOwner i := by
  have hc : C.zeroFanVertices.card=1 := by
    rw [C.zeroFanVertices_card hB hk (by omega),hk,hK]
  obtain ⟨i,hi,hunique⟩ := Finset.card_eq_one_iff_existsUnique.mp hc
  refine ⟨i,?_,?_⟩
  · exact (D.ownerSteps_zero_iff (Or.inl hB) _ _).mp ((C.mem_zeroFanVertices i).mp hi)
  · intro j hj
    exact hunique j ((C.mem_zeroFanVertices j).mpr
      ((D.ownerSteps_zero_iff (Or.inl hB) _ _).mpr hj))

theorem thirteen_repeated_owner_exact_occurrences
    (hB : D.B=13) (hk : C.cycle.length=8) (hK : C.K=7)
    (i : Fin C.cycle.length) (hsame : C.previousOwner i=C.nextOwner i)
    (j : Fin C.cycle.length) :
    C.nextOwner j=C.nextOwner i ↔ j=C.previous i ∨ j=i := by
  obtain ⟨z,hz,hunique⟩ := C.thirteen_repeated_owner_consecutive hB hk hK
  have hzero_unique (a : Fin C.cycle.length) (ha : C.fanSteps a=0) : a=i := by
    have ha' := (D.ownerSteps_zero_iff (Or.inl hB) _ _).mp ha
    exact (hunique a ha').trans (hunique i hsame).symm
  have hprevpos : 0<C.fanSteps (C.previous i) := by
    by_contra hn
    exact C.previous_ne_self i (hzero_unique _ (by omega))
  constructor
  · intro hj
    by_cases hji : j=i
    · exact Or.inr hji
    · left
      have hjpos : 0<C.fanSteps j := by
        by_contra hn
        exact hji (hzero_unique _ (by omega))
      apply C.positive_arrivals_injective hB hk j (C.previous i) hjpos hprevpos
      exact hj.trans hsame.symm
  · rintro (rfl | rfl)
    · exact hsame
    · rfl

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Lower.Classification

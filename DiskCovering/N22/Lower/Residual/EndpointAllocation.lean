module

public import DiskCovering.N22.Lower.Residual.ActualEndpoints

@[expose] public section

namespace DiskCovering.N22.Classification

open scoped BigOperators
open Residual RectangleGate RadialBudgets
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

theorem sum_supportFibers {M : Type*} [AddCommMonoid M]
    (f : Fin C.cycle.length → M) :
    (∑ j : Fin C.K,∑ e ∈ C.supportFiber j,f e)=∑ e,f e := by
  classical
  simp only [supportFiber,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  obtain ⟨j,hj⟩ := C.support_owner_used e
  have heq (l : Fin C.K) : (C.support e).owner=C.usedOwner l ↔ l=j := by
    constructor
    · intro h
      exact C.usedOwner_injective (h.symm.trans hj.symm)
    · rintro rfl
      exact hj.symm
  simp only [heq]
  simp

theorem sum_endpoints {M : Type*} [AddCommMonoid M]
    (j : Fin C.K) (f : C.Endpoint → M) :
    (∑ e ∈ C.endpoints j,f e)=
      ∑ i ∈ C.supportFiber j,(f (i,0)+f (i,1)) := by
  rw [endpoints,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  simp [Fin.sum_univ_succ]

theorem sum_ordinaryEndpoints {M : Type*} [AddCommMonoid M]
    (o : Fin C.cycle.length) (j : Fin C.K) (f : C.Endpoint → M) :
    (∑ e ∈ C.ordinaryEndpoints o j,f e)=
      ∑ e ∈ C.endpoints j,if C.endpointVertex e=o then 0 else f e := by
  simp only [ordinaryEndpoints,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : C.endpointVertex e=o <;> simp [h]

theorem sum_ordinary_vertices (o : Fin C.cycle.length) (f : Fin C.cycle.length → ℝ) :
    (∑ j : Fin C.K,∑ e ∈ C.ordinaryEndpoints o j,f (C.endpointVertex e))=
      2*(∑ i ∈ Finset.univ.erase o,f i) := by
  let F : Fin C.cycle.length → ℝ := fun i => if i=o then 0 else f i
  have he (j : Fin C.K) :
      (∑ e ∈ C.ordinaryEndpoints o j,f (C.endpointVertex e))=
        ∑ i ∈ C.supportFiber j,(F i+F (finRotate C.cycle.length i)) := by
    rw [C.sum_ordinaryEndpoints,C.sum_endpoints]
    apply Finset.sum_congr rfl
    intro i _
    simp [endpointVertex,F]
  simp_rw [he]
  rw [C.sum_supportFibers,Finset.sum_add_distrib,Equiv.sum_comp]
  have hf : (∑ i,F i)=∑ i ∈ Finset.univ.erase o,f i := by
    classical
    rw [← Finset.sum_erase_add Finset.univ F (Finset.mem_univ o)]
    simp only [F,ite_eq_left rfl,add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    exact ite_eq_right (Finset.mem_erase.mp hi).1
  rw [hf]
  ring

theorem endpoints_card (j : Fin C.K) : (C.endpoints j).card=2*C.multiplicity j := by
  simp [endpoints,multiplicity,Finset.card_product,Nat.mul_comm]

def originEndpoints (o : Fin C.cycle.length) (j : Fin C.K) : Finset C.Endpoint :=
  (C.endpoints j).filter (fun e => C.endpointVertex e=o)

theorem ordinary_origin_card (o : Fin C.cycle.length) (j : Fin C.K) :
    (C.ordinaryEndpoints o j).card+(C.originEndpoints o j).card=2*C.multiplicity j := by
  classical
  rw [← C.endpoints_card j]
  simp only [ordinaryEndpoints,originEndpoints,Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : C.endpointVertex e=o <;> simp [h]

theorem next_eq_iff_previous (e o : Fin C.cycle.length) :
    finRotate C.cycle.length e=o ↔ e=C.previous o := by
  constructor
  · intro h
    apply (finRotate C.cycle.length).injective
    rw [h,C.next_previous]
  · rintro rfl
    exact C.next_previous o

theorem originEndpoints_card (o : Fin C.cycle.length) (l r j : Fin C.K)
    (hl : C.usedOwner l=C.previousOwner o) (hr : C.usedOwner r=C.nextOwner o) :
    (C.originEndpoints o j).card=(if j=l then 1 else 0)+(if j=r then 1 else 0) := by
  classical
  have ho : o∈C.supportFiber j ↔ j=r := by
    rw [C.mem_supportFiber]
    constructor
    · intro h
      exact C.usedOwner_injective (h.symm.trans hr.symm)
    · rintro rfl
      exact hr.symm
  have hp : C.previous o∈C.supportFiber j ↔ j=l := by
    rw [C.mem_supportFiber]
    constructor
    · intro h
      exact C.usedOwner_injective (h.symm.trans hl.symm)
    · rintro rfl
      exact hl.symm
  rw [originEndpoints,Finset.card_eq_sum_ones,Finset.sum_filter,C.sum_endpoints]
  simp only [C.endpointVertex_zero,C.endpointVertex_one,
    C.next_eq_iff_previous,Finset.sum_add_distrib]
  simp [ho,hp,Nat.add_comm]

theorem ordinaryEndpoints_card (o : Fin C.cycle.length) (l r j : Fin C.K)
    (hl : C.usedOwner l=C.previousOwner o) (hr : C.usedOwner r=C.nextOwner o) :
    (C.ordinaryEndpoints o j).card+(if j=l then 1 else 0)+(if j=r then 1 else 0)=
      2*C.multiplicity j := by
  have h := C.ordinary_origin_card o j
  rw [C.originEndpoints_card o l r j hl hr] at h
  omega

def endpointResource (paired : Bool) (e : C.Endpoint) : ℝ :=
  resource paired (C.normalizedRadius (C.endpointVertex e))

def ownerResource (paired : Bool) (o : Fin C.cycle.length) (j : Fin C.K) : ℝ :=
  (∑ e ∈ C.ordinaryEndpoints o j,C.endpointResource paired e)/2

theorem ownerResource_sum (paired : Bool) (o : Fin C.cycle.length) :
    (∑ j : Fin C.K,C.ownerResource paired o j)=
      ∑ i ∈ Finset.univ.erase o,resource paired (C.normalizedRadius i) := by
  simp only [ownerResource,← Finset.sum_div]
  rw [show (∑ j : Fin C.K,∑ e ∈ C.ordinaryEndpoints o j,C.endpointResource paired e)=
      2*(∑ i ∈ Finset.univ.erase o,resource paired (C.normalizedRadius i)) from
    C.sum_ordinary_vertices o (fun i => resource paired (C.normalizedRadius i))]
  ring

theorem paired_owner_resource (hcount : C.cycle.length=D.I) (o : Fin C.cycle.length) :
    21/10-(RadialBudgets.originPaired : ℝ)≤∑ j : Fin C.K,C.ownerResource true o j := by
  rw [C.ownerResource_sum]
  exact ordinary_resource_lower (fun i => RadialFootprint.paired (C.normalizedRadius i)) o
    (21/10) (RadialBudgets.originPaired : ℝ) (C.actual_paired_resource hcount)
    (origin_paired_upper (C.normalizedRadius_lower o))

theorem small_owner_resource (hcount : C.cycle.length=D.I) (o : Fin C.cycle.length) :
    1-(RadialBudgets.originSmall : ℝ)≤∑ j : Fin C.K,C.ownerResource false o j := by
  rw [C.ownerResource_sum]
  exact ordinary_resource_lower (fun i => RadialFootprint.small (C.normalizedRadius i)) o
    1 (RadialBudgets.originSmall : ℝ) (C.actual_small_resource hcount)
    (origin_small_upper (C.normalizedRadius_lower o))

def ordinaryAngleSum (o : Fin C.cycle.length) (j : Fin C.K) : ℝ :=
  ∑ e ∈ C.ordinaryEndpoints o j,C.endpointAngle e

def markedEndpointBound (o : Fin C.cycle.length) (j : Fin C.K) (e : C.Endpoint) : ℝ :=
  if C.endpointVertex e=o then RectangleGate.H (C.arcPartition.usedArc j)
  else C.endpointAngle e

theorem markedEndpointBound_sum (o : Fin C.cycle.length) (j : Fin C.K) :
    (∑ e ∈ C.endpoints j,C.markedEndpointBound o j e)=
      C.ordinaryAngleSum o j+(C.originEndpoints o j).card*RectangleGate.H (C.arcPartition.usedArc j) := by
  classical
  rw [ordinaryAngleSum,C.sum_ordinaryEndpoints,originEndpoints,
    Finset.card_eq_sum_ones,Finset.sum_filter]
  push_cast
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : C.endpointVertex e=o <;> simp [markedEndpointBound,h]

theorem ownerWidth_le_marked_endpoints (o : Fin C.cycle.length)
    (ho : C.cycle.vertex o=D.originSite) (j : Fin C.K) :
    C.ownerWidth j≤(C.ordinaryAngleSum o j+
      (C.originEndpoints o j).card*RectangleGate.H (C.arcPartition.usedArc j))/2 := by
  have hbound := C.ownerWidth_le_sum_bounds j
    (fun i => (C.markedEndpointBound o j (i,0)+C.markedEndpointBound o j (i,1))/2) (by
      intro i hi
      have h0 : (i,0)∈C.endpoints j := Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩
      have h1 : (i,1)∈C.endpoints j := Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩
      have hp (e : C.Endpoint) (he : e∈C.endpoints j) :
          C.endpointAngle e≤C.markedEndpointBound o j e := by
        by_cases h : C.endpointVertex e=o
        · simpa [markedEndpointBound,h] using C.endpoint_origin_angle o ho j e he h
        · simp [markedEndpointBound,h]
      have hh := C.edgeWidth_le_endpoint_angles i
      have hh0 := hp (i,0) h0
      have hh1 := hp (i,1) h1
      change C.edgeWidth i≤(C.endpointAngle (i,0)+C.endpointAngle (i,1))/2 at hh
      linarith)
  rw [← Finset.sum_div,← C.sum_endpoints,C.markedEndpointBound_sum] at hbound
  exact hbound

theorem ownerWidth_le_mixed_endpoints (o : Fin C.cycle.length)
    (ho : C.cycle.vertex o=D.originSite) (j : Fin C.K)
    {τ : ℝ} (hτ0 : 0≤τ) (hτ1 : τ≤1) :
    C.ownerWidth j≤τ*RectangleGate.G (C.arcPartition.usedArc j)+
      (1-τ)*(C.ordinaryAngleSum o j+
        (C.originEndpoints o j).card*RectangleGate.H (C.arcPartition.usedArc j))/2 := by
  have hg := C.ownerWidth_le_repeated j
  have he := C.ownerWidth_le_marked_endpoints o ho j
  have h1 := mul_le_mul_of_nonneg_left hg hτ0
  have h2 := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hτ1)
  change C.ownerWidth j≤RectangleGate.G (C.arcPartition.usedArc j) at hg
  dsimp [RectangleGate.G,RadialCalculus.radial,ownerDistance,capacity] at h1
  change τ*C.ownerWidth j≤τ*RectangleGate.G (C.arcPartition.usedArc j) at h1
  nlinarith

theorem same_double_fiber_eq (o : Fin C.cycle.length) (j : Fin C.K)
    (hm : C.multiplicity j=2) (hj : C.usedOwner j=C.nextOwner o)
    (hsame : C.previousOwner o=C.nextOwner o) :
    C.supportFiber j={C.previous o,o} := by
  classical
  have hsub : ({C.previous o,o} : Finset (Fin C.cycle.length))⊆C.supportFiber j := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact (C.mem_supportFiber _ _).2 (hsame.trans hj.symm)
    · have h := Finset.mem_singleton.mp he
      subst e
      exact (C.mem_supportFiber _ _).2 hj.symm
  symm
  apply Finset.eq_of_subset_of_card_le hsub
  change C.multiplicity j≤({C.previous o,o} : Finset (Fin C.cycle.length)).card
  simp [hm,C.previous_ne_self o]

theorem ordinaryEndpoints_same_double (o : Fin C.cycle.length) (j : Fin C.K)
    (hm : C.multiplicity j=2) (hj : C.usedOwner j=C.nextOwner o)
    (hsame : C.previousOwner o=C.nextOwner o) :
    C.ordinaryEndpoints o j={(C.previous o,0),(o,1)} := by
  classical
  ext e
  rcases e with ⟨i,b⟩
  rw [ordinaryEndpoints,endpoints,C.same_double_fiber_eq o j hm hj hsame]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := h01.symm
  change (i, b) ∈ ({C.previous o,o} ×ˢ Finset.univ).filter
    (fun e => C.endpointVertex e ≠ o) ↔ (i,b) ∈ {(C.previous o,0),(o,1)}
  fin_cases b
  · change (i, (0:Fin 2)) ∈ _ ↔ (i, (0:Fin 2)) ∈ _
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_univ,and_true,
      C.endpointVertex_zero,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
      h01,and_false,or_false,and_true]
    exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨Or.inl h,h ▸ C.previous_ne_self o⟩⟩
  · change (i, (1:Fin 2)) ∈ _ ↔ (i, (1:Fin 2)) ∈ _
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_univ,and_true,
      C.endpointVertex_one,Finset.mem_insert,Finset.mem_singleton,
      Prod.mk.injEq,h10,and_false,false_or,and_true]
    constructor
    · intro h
      exact h.1.resolve_left fun he => h.2 ((C.next_eq_iff_previous _ _).mpr he)
    · intro heq
      subst i
      exact ⟨Or.inr rfl, fun he => (C.previous_ne_self o) ((C.next_eq_iff_previous _ _).mp he).symm⟩

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Classification

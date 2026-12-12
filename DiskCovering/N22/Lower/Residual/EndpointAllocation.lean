module

public import DiskCovering.N22.Lower.Residual.ActualEndpoints

@[expose] public section

namespace DiskCovering.N22.Lower.Residual.Classification
open DiskCovering.N22.Lower.Classification (StrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)

open scoped BigOperators
open Compact.RectangleGate DiskCovering.N22.Lower.Residual.RadialBudgets
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle
open DiskCovering.N22.Lower.Classification.StrictVoronoiCover.ActualAngularCycle (K actual_paired_resource actual_small_resource arcPartition edgeWidth edgeWidth_le_endpoint_angles mem_supportFiber nextOwner next_previous normalizedRadius normalizedRadius_lower ownerWidth ownerWidth_le_repeated ownerWidth_le_sum_bounds previous previousOwner previous_ne_self supportFiber support_owner_used usedOwner usedOwner_injective)
open DiskCovering.N22.Lower.Classification.StrictVoronoiCover (ActualAngularCycle I originSite)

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
    (j : Fin C.K) (f : (Endpoint C) → M) :
    (∑ e ∈ (endpoints C) j,f e)=
      ∑ i ∈ C.supportFiber j,(f (i,0)+f (i,1)) := by
  rw [endpoints,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  simp [Fin.sum_univ_succ]

theorem sum_ordinaryEndpoints {M : Type*} [AddCommMonoid M]
    (o : Fin C.cycle.length) (j : Fin C.K) (f : (Endpoint C) → M) :
    (∑ e ∈ (ordinaryEndpoints C) o j,f e)=
      ∑ e ∈ (endpoints C) j,if (endpointVertex C) e=o then 0 else f e := by
  simp only [ordinaryEndpoints,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : (endpointVertex C) e=o <;> simp [h]

theorem sum_ordinary_vertices (o : Fin C.cycle.length) (f : Fin C.cycle.length → ℝ) :
    (∑ j : Fin C.K,∑ e ∈ (ordinaryEndpoints C) o j,f ((endpointVertex C) e))=
      2*(∑ i ∈ Finset.univ.erase o,f i) := by
  let F : Fin C.cycle.length → ℝ := fun i => if i=o then 0 else f i
  have he (j : Fin C.K) :
      (∑ e ∈ (ordinaryEndpoints C) o j,f ((endpointVertex C) e))=
        ∑ i ∈ C.supportFiber j,(F i+F (finRotate C.cycle.length i)) := by
    rw [(sum_ordinaryEndpoints C),(sum_endpoints C)]
    apply Finset.sum_congr rfl
    intro i _
    simp [endpointVertex,F]
  simp_rw [he]
  rw [(sum_supportFibers C),Finset.sum_add_distrib,Equiv.sum_comp]
  have hf : (∑ i,F i)=∑ i ∈ Finset.univ.erase o,f i := by
    classical
    rw [← Finset.sum_erase_add Finset.univ F (Finset.mem_univ o)]
    simp only [F,ite_eq_left rfl,add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    exact ite_eq_right (Finset.mem_erase.mp hi).1
  rw [hf]
  ring

theorem endpoints_card (j : Fin C.K) : ((endpoints C) j).card=2*C.multiplicity j := by
  simp [endpoints,DiskCovering.N22.Lower.Classification.StrictVoronoiCover.ActualAngularCycle.multiplicity,Finset.card_product,Nat.mul_comm]

def originEndpoints (o : Fin C.cycle.length) (j : Fin C.K) : Finset (Endpoint C) :=
  ((endpoints C) j).filter (fun e => (endpointVertex C) e=o)

theorem ordinary_origin_card (o : Fin C.cycle.length) (j : Fin C.K) :
    ((ordinaryEndpoints C) o j).card+((originEndpoints C) o j).card=2*C.multiplicity j := by
  classical
  rw [← (endpoints_card C) j]
  simp only [ordinaryEndpoints,originEndpoints,Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : (endpointVertex C) e=o <;> simp [h]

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
    ((originEndpoints C) o j).card=(if j=l then 1 else 0)+(if j=r then 1 else 0) := by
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
  rw [originEndpoints,Finset.card_eq_sum_ones,Finset.sum_filter,(sum_endpoints C)]
  simp only [(endpointVertex_zero C),(endpointVertex_one C),
    (next_eq_iff_previous C),Finset.sum_add_distrib]
  simp [ho,hp,Nat.add_comm]

theorem ordinaryEndpoints_card (o : Fin C.cycle.length) (l r j : Fin C.K)
    (hl : C.usedOwner l=C.previousOwner o) (hr : C.usedOwner r=C.nextOwner o) :
    ((ordinaryEndpoints C) o j).card+(if j=l then 1 else 0)+(if j=r then 1 else 0)=
      2*C.multiplicity j := by
  have h := (ordinary_origin_card C) o j
  rw [(originEndpoints_card C) o l r j hl hr] at h
  omega

def endpointResource (paired : Bool) (e : (Endpoint C)) : ℝ :=
  resource paired (C.normalizedRadius ((endpointVertex C) e))

def ownerResource (paired : Bool) (o : Fin C.cycle.length) (j : Fin C.K) : ℝ :=
  (∑ e ∈ (ordinaryEndpoints C) o j,(endpointResource C) paired e)/2

theorem ownerResource_sum (paired : Bool) (o : Fin C.cycle.length) :
    (∑ j : Fin C.K,(ownerResource C) paired o j)=
      ∑ i ∈ Finset.univ.erase o,resource paired (C.normalizedRadius i) := by
  simp only [ownerResource,← Finset.sum_div]
  rw [show (∑ j : Fin C.K,∑ e ∈ (ordinaryEndpoints C) o j,(endpointResource C) paired e)=
      2*(∑ i ∈ Finset.univ.erase o,resource paired (C.normalizedRadius i)) from
    (sum_ordinary_vertices C) o (fun i => resource paired (C.normalizedRadius i))]
  ring

theorem paired_owner_resource (hcount : C.cycle.length=D.I) (o : Fin C.cycle.length) :
    21/10-(DiskCovering.N22.Lower.Residual.RadialBudgets.originPaired : ℝ)≤∑ j : Fin C.K,(ownerResource C) true o j := by
  rw [(ownerResource_sum C)]
  exact ordinary_resource_lower (fun i => DiskCovering.N22.Lower.Residual.RadialFootprint.paired (C.normalizedRadius i)) o
    (21/10) (DiskCovering.N22.Lower.Residual.RadialBudgets.originPaired : ℝ) (C.actual_paired_resource hcount)
    (origin_paired_upper (C.normalizedRadius_lower o))

theorem small_owner_resource (hcount : C.cycle.length=D.I) (o : Fin C.cycle.length) :
    1-(DiskCovering.N22.Lower.Residual.RadialBudgets.originSmall : ℝ)≤∑ j : Fin C.K,(ownerResource C) false o j := by
  rw [(ownerResource_sum C)]
  exact ordinary_resource_lower (fun i => DiskCovering.N22.Lower.Residual.RadialFootprint.small (C.normalizedRadius i)) o
    1 (DiskCovering.N22.Lower.Residual.RadialBudgets.originSmall : ℝ) (C.actual_small_resource hcount)
    (origin_small_upper (C.normalizedRadius_lower o))

def ordinaryAngleSum (o : Fin C.cycle.length) (j : Fin C.K) : ℝ :=
  ∑ e ∈ (ordinaryEndpoints C) o j,(endpointAngle C) e

def markedEndpointBound (o : Fin C.cycle.length) (j : Fin C.K) (e : (Endpoint C)) : ℝ :=
  if (endpointVertex C) e=o then Compact.RectangleGate.H (C.arcPartition.usedArc j)
  else (endpointAngle C) e

theorem markedEndpointBound_sum (o : Fin C.cycle.length) (j : Fin C.K) :
    (∑ e ∈ (endpoints C) j,(markedEndpointBound C) o j e)=
      (ordinaryAngleSum C) o j+((originEndpoints C) o j).card*Compact.RectangleGate.H (C.arcPartition.usedArc j) := by
  classical
  rw [ordinaryAngleSum,(sum_ordinaryEndpoints C),originEndpoints,
    Finset.card_eq_sum_ones,Finset.sum_filter]
  push_cast
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : (endpointVertex C) e=o <;> simp [markedEndpointBound,h]

theorem ownerWidth_le_marked_endpoints (o : Fin C.cycle.length)
    (ho : C.cycle.vertex o=D.originSite) (j : Fin C.K) :
    C.ownerWidth j≤((ordinaryAngleSum C) o j+
      ((originEndpoints C) o j).card*Compact.RectangleGate.H (C.arcPartition.usedArc j))/2 := by
  have hbound := C.ownerWidth_le_sum_bounds j
    (fun i => ((markedEndpointBound C) o j (i,0)+(markedEndpointBound C) o j (i,1))/2) (by
      intro i hi
      have h0 : (i,0)∈(endpoints C) j := Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩
      have h1 : (i,1)∈(endpoints C) j := Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩
      have hp (e : (Endpoint C)) (he : e∈(endpoints C) j) :
          (endpointAngle C) e≤(markedEndpointBound C) o j e := by
        by_cases h : (endpointVertex C) e=o
        · simpa [markedEndpointBound,h] using (endpoint_origin_angle C) o ho j e he h
        · simp [markedEndpointBound,h]
      have hh := C.edgeWidth_le_endpoint_angles i
      have hh0 := hp (i,0) h0
      have hh1 := hp (i,1) h1
      change C.edgeWidth i≤((endpointAngle C) (i,0)+(endpointAngle C) (i,1))/2 at hh
      linarith)
  rw [← Finset.sum_div,← (sum_endpoints C),(markedEndpointBound_sum C)] at hbound
  exact hbound

theorem ownerWidth_le_mixed_endpoints (o : Fin C.cycle.length)
    (ho : C.cycle.vertex o=D.originSite) (j : Fin C.K)
    {τ : ℝ} (hτ0 : 0≤τ) (hτ1 : τ≤1) :
    C.ownerWidth j≤τ*Compact.RectangleGate.G (C.arcPartition.usedArc j)+
      (1-τ)*((ordinaryAngleSum C) o j+
        ((originEndpoints C) o j).card*Compact.RectangleGate.H (C.arcPartition.usedArc j))/2 := by
  have hg := C.ownerWidth_le_repeated j
  have he := (ownerWidth_le_marked_endpoints C) o ho j
  have h1 := mul_le_mul_of_nonneg_left hg hτ0
  have h2 := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hτ1)
  change C.ownerWidth j≤Compact.RectangleGate.G (C.arcPartition.usedArc j) at hg
  dsimp [Compact.RectangleGate.G,DiskCovering.N22.Lower.Residual.RadialCalculus.radial,ownerDistance,capacity] at h1
  change τ*C.ownerWidth j≤τ*Compact.RectangleGate.G (C.arcPartition.usedArc j) at h1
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
    (ordinaryEndpoints C) o j={(C.previous o,0),(o,1)} := by
  classical
  ext e
  rcases e with ⟨i,b⟩
  rw [ordinaryEndpoints,endpoints,(same_double_fiber_eq C) o j hm hj hsame]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := h01.symm
  change (i, b) ∈ ({C.previous o,o} ×ˢ Finset.univ).filter
    (fun e => (endpointVertex C) e ≠ o) ↔ (i,b) ∈ {(C.previous o,0),(o,1)}
  fin_cases b
  · change (i, (0:Fin 2)) ∈ _ ↔ (i, (0:Fin 2)) ∈ _
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_univ,and_true,
      (endpointVertex_zero C),Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
      h01,and_false,or_false,and_true]
    exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨Or.inl h,h ▸ C.previous_ne_self o⟩⟩
  · change (i, (1:Fin 2)) ∈ _ ↔ (i, (1:Fin 2)) ∈ _
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_univ,and_true,
      (endpointVertex_one C),Finset.mem_insert,Finset.mem_singleton,
      Prod.mk.injEq,h10,and_false,false_or,and_true]
    constructor
    · intro h
      exact h.1.resolve_left fun he => h.2 (((next_eq_iff_previous C) _ _).mpr he)
    · intro heq
      subst i
      exact ⟨Or.inr rfl, fun he => (C.previous_ne_self o) (((next_eq_iff_previous C) _ _).mp he).symm⟩

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Lower.Residual.Classification

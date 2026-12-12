module

public import DiskCovering.N23.Lower.Residual.R1.CappedOwnerResource
public import DiskCovering.N23.Lower.Classification.SharedEarPhaseExact

@[expose] public section

/-! Original-owner accounting for the eight distinct selected charges
of a capped R1 root star. The two cap endpoints keep their actual full
footprints; all other arguments are their original responsibility arcs. -/

namespace DiskCovering.N23.Lower.Residual.R1.CappedDistinctBudget
open Root (U gapCap)

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover Classification.StrictVoronoiCover.OriginEarStar Energy.SupportCapacity
open DiskCovering.N23.Lower.Geometry.SharedEarPhase DiskCovering.N23.Lower.Residual.R1.CappedOwnerResource
open scoped BigOperators Classical
noncomputable section
variable {D : StrictVoronoiCover} (S : OriginStar D) (E : D.B14Ear)

def capNumber (hz : ShellNeighbors D S) : ℕ :=
  (selectedUsedOwners D S hz ∩ E.capIndices).card

def normalNumber (hz : ShellNeighbors D S) : ℕ :=
  ((Finset.univ : Finset (NormalFace D S)).filter
    (fun n => chargeOwner D S hz (.inl n) ∈ E.capIndices)).card

def portNumber (hz : ShellNeighbors D S) : ℕ :=
  ((Finset.univ : Finset (PatchFace D S × Fin 2)).filter
    (fun p => chargeOwner D S hz (.inr p) ∈ E.capIndices)).card

def resourceTerm (j : ℕ) (a : ℝ) : ℝ :=
  if j=0 then a else if j=1 then DiskCovering.N23.Lower.Geometry.OneCapEnvelope.allowance a
  else DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap a

theorem selected_supported (hz : ShellNeighbors D S) :
    Supported (selectedUsedOwners D S hz) := by
  intro o ho
  obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp ho
  exact ⟨chargeEdge D S hz c,rfl⟩

theorem selected_card (hz : ShellNeighbors D S)
    (hinj : Function.Injective (chargeOwner D S hz)) :
    (selectedUsedOwners D S hz).card=Fintype.card (Charge D S) := by
  rw [selectedUsedOwners,Finset.card_image_of_injective _ hinj,Finset.card_univ]

theorem cap_number_eq (hz : ShellNeighbors D S)
    (hinj : Function.Injective (chargeOwner D S hz)) :
    capNumber S E hz=normalNumber S E hz+portNumber S E hz := by
  let J := (Finset.univ : Finset (Charge D S)).filter
    (fun c => chargeOwner D S hz c ∈ E.capIndices)
  have himage : selectedUsedOwners D S hz ∩ E.capIndices=J.image (chargeOwner D S hz) := by
    ext o
    simp only [selectedUsedOwners,J,Finset.mem_inter,Finset.mem_image,
      Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨c,hc⟩,ho⟩
      exact ⟨c,hc.symm ▸ ho,hc⟩
    · rintro ⟨c,ho,rfl⟩
      exact ⟨⟨c,rfl⟩,ho⟩
  unfold capNumber
  rw [himage,Finset.card_image_of_injective _ hinj]
  simp only [J,normalNumber,portNumber,Finset.card_eq_sum_ones,Finset.sum_filter,
    Fintype.sum_sum_type]

theorem cap_number_le_two (hz : ShellNeighbors D S) (hq : D.outsideCentral.card=0) :
    capNumber S E hz ≤ 2 :=
  cap_inter_card_le_two E hq _ (selected_supported S hz)

theorem number_bounds (hz : ShellNeighbors D S) :
    normalNumber S E hz ≤ Fintype.card (NormalFace D S) ∧
      portNumber S E hz ≤ 2*Fintype.card (PatchFace D S) := by
  constructor
  · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_univ)
  · have h := Finset.card_le_card (Finset.filter_subset
      (fun p : PatchFace D S × Fin 2 => chargeOwner D S hz (.inr p) ∈ E.capIndices) Finset.univ)
    simpa only [portNumber,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Nat.mul_comm] using h

theorem normal_outside_of_zero (hz : ShellNeighbors D S)
    (hn : normalNumber S E hz=0) (n : NormalFace D S) :
    chargeOwner D S hz (.inl n) ∉ E.capIndices := by
  intro ho
  have he : ((Finset.univ : Finset (NormalFace D S)).filter
      (fun f => chargeOwner D S hz (.inl f) ∈ E.capIndices))=∅ :=
    Finset.card_eq_zero.mp hn
  have hmem : n ∈ ((Finset.univ : Finset (NormalFace D S)).filter
      (fun f => chargeOwner D S hz (.inl f) ∈ E.capIndices)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ n, ho⟩
  rw [he] at hmem
  exact Finset.notMem_empty n hmem

theorem port_selected_of_full (hz : ShellNeighbors D S)
    (hp : portNumber S E hz=Fintype.card (PatchFace D S × Fin 2))
    (p : PatchFace D S × Fin 2) :
    chargeOwner D S hz (.inr p) ∈ E.capIndices := by
  have he : ((Finset.univ : Finset (PatchFace D S × Fin 2)).filter
      (fun f => chargeOwner D S hz (.inr f) ∈ E.capIndices))=Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    rw [Finset.card_univ]
    exact hp.ge
  have hmem : p ∈ ((Finset.univ : Finset (PatchFace D S × Fin 2)).filter
      (fun f => chargeOwner D S hz (.inr f) ∈ E.capIndices)) := by
    rw [he]
    exact Finset.mem_univ p
  exact (Finset.mem_filter.mp hmem).2

theorem endpoint_selected (hz : ShellNeighbors D S) (c : Charge D S)
    (hc : chargeOwner D S hz c ∈ E.capIndices) :
    endpoint E (selectedUsedOwners D S hz) (chargeOwner D S hz c)=
      resourceTerm (capNumber S E hz) (arcs E (chargeOwner D S hz c)) := by
  have hused : chargeOwner D S hz c ∈ selectedUsedOwners D S hz :=
    Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩
  have hj : capNumber S E hz ≠ 0 := by
    intro hzero
    have he := Finset.card_eq_zero.mp hzero
    exact (Finset.notMem_empty _)
      (he ▸ Finset.mem_inter.mpr ⟨hused,hc⟩)
  have hcount : (selectedUsedOwners D S hz ∩ E.capIndices).card ≠ 0 := hj
  simp only [DiskCovering.N23.Lower.Residual.R1.CappedOwnerResource.endpoint,arcs,ite_eq_left hc,resourceTerm,capNumber,ite_eq_right hcount]

theorem point_price (hz : ShellNeighbors D S) (c : Charge D S)
    {f : ℝ → ℝ} {price outside inside : ℝ}
    (h0 : ∀ a ∈ physicalDomain U,f a+price*a ≤ outside)
    (h1 : ∀ a ∈ physicalDomain U,
      f a+price*resourceTerm (capNumber S E hz) a ≤ inside) :
    f (arcs E (chargeOwner D S hz c))+
        price*endpoint E (selectedUsedOwners D S hz) (chargeOwner D S hz c) ≤
      if chargeOwner D S hz c ∈ E.capIndices then inside else outside := by
  by_cases hc : chargeOwner D S hz c ∈ E.capIndices
  · rw [ite_eq_left hc,endpoint_selected S E hz c hc]
    exact h1 _ (arcs_physical E _)
  · simp only [DiskCovering.N23.Lower.Residual.R1.CappedOwnerResource.endpoint,arcs,ite_eq_right hc]
    exact h0 _ (D.physical_arc _)

theorem binary_sum {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] (b c : ℝ) :
    (∑ a : α,if P a then c else b)=
      (Fintype.card α : ℝ)*b+(((Finset.univ : Finset α).filter P).card : ℝ)*(c-b) := by
  have he (a : α) : (if P a then c else b)=b+(if P a then c-b else 0) := by
    by_cases h : P a <;> simp [h]
  simp_rw [he]
  rw [Finset.sum_add_distrib,←Finset.sum_filter]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem charge_ledger (hz : ShellNeighbors D S) (hq : D.outsideCentral.card=0)
    (hinj : Function.Injective (chargeOwner D S hz))
    (v cost : Charge D S → ℝ) {price correction : ℝ} (hprice : 0 ≤ price)
    (hd : 1 ≤ (∑ c : Charge D S,v c)+correction)
    (hpoint : ∀ c : Charge D S,v c+
      price*endpoint E (selectedUsedOwners D S hz) (chargeOwner D S hz c) ≤ cost c) :
    1 ≤ (∑ c : Charge D S,cost c)+correction+
      price*(if capNumber S E hz=0 then (1/6 : ℝ) else 0)-price+
      price*((D.B : ℝ)-3-(Fintype.card (Charge D S) : ℝ)+
        (capNumber S E hz : ℝ))*(gapCap : ℝ) := by
  have hp := Finset.sum_le_sum (fun c (_ : c ∈ (Finset.univ : Finset (Charge D S))) => hpoint c)
  have hr := resource E hq _ (selected_supported S hz)
  have he : (∑ o ∈ selectedUsedOwners D S hz,endpoint E (selectedUsedOwners D S hz) o)=
      ∑ c : Charge D S,endpoint E (selectedUsedOwners D S hz) (chargeOwner D S hz c) := by
    rw [selectedUsedOwners,Finset.sum_image]
    exact fun _ _ _ _ h => hinj h
  rw [he,selected_card S hz hinj] at hr
  have hresource := mul_le_mul_of_nonneg_left hr hprice
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hp
  change 1 ≤ (∑ c : Charge D S,cost c)+correction+
      price*unused E (selectedUsedOwners D S hz)-price+
      price*((D.B : ℝ)-3-(Fintype.card (Charge D S) : ℝ)+
        (capNumber S E hz : ℝ))*(gapCap : ℝ)
  dsimp only [capNumber] at *
  nlinarith only [hd,hp,hresource]

theorem budget (hz : ShellNeighbors D S) (hq : D.outsideCentral.card=0)
    (hinj : Function.Injective (chargeOwner D S hz))
    {η k price N0 P0 Nj Pj : ℝ}
    (hprice : 0 ≤ price)
    (hd : 1 ≤ (∑ c : Charge D S,exactPhaseCharge D S hz (arcs E) η k c)+2*η)
    (hN0 : ∀ a ∈ physicalDomain U,pricedEnvelope .E U η a+price*a ≤ N0)
    (hP0 : ∀ a ∈ physicalDomain U,exactPort η k a+price*a ≤ P0)
    (hNj : ∀ a ∈ physicalDomain U,
      pricedEnvelope .E U η a+price*resourceTerm (capNumber S E hz) a ≤ Nj)
    (hPj : ∀ a ∈ physicalDomain U,
      exactPort η k a+price*resourceTerm (capNumber S E hz) a ≤ Pj) :
    1 ≤ (Fintype.card (NormalFace D S) : ℝ)*N0+
      (normalNumber S E hz : ℝ)*(Nj-N0)+
      2*(Fintype.card (PatchFace D S) : ℝ)*P0+
      (portNumber S E hz : ℝ)*(Pj-P0)+2*η+
      price*(if capNumber S E hz=0 then (1/6 : ℝ) else 0)-price+
      price*((D.B : ℝ)-3-(Fintype.card (Charge D S) : ℝ)+
        (capNumber S E hz : ℝ))*(gapCap : ℝ) := by
  have hpoint (c : Charge D S) :
      exactPhaseCharge D S hz (arcs E) η k c+
          price*endpoint E (selectedUsedOwners D S hz) (chargeOwner D S hz c) ≤
        match c with
        | .inl n => if chargeOwner D S hz (.inl n) ∈ E.capIndices then Nj else N0
        | .inr p => if chargeOwner D S hz (.inr p) ∈ E.capIndices then Pj else P0 := by
    cases c with
    | inl n => exact point_price S E hz (.inl n) hN0 hNj
    | inr p => exact point_price S E hz (.inr p) hP0 hPj
  have hp := Finset.sum_le_sum (fun c (_ : c ∈ (Finset.univ : Finset (Charge D S))) => hpoint c)
  have hr := resource E hq _ (selected_supported S hz)
  have he : (∑ o ∈ selectedUsedOwners D S hz,endpoint E (selectedUsedOwners D S hz) o)=
      ∑ c : Charge D S,endpoint E (selectedUsedOwners D S hz) (chargeOwner D S hz c) := by
    rw [selectedUsedOwners,Finset.sum_image]
    exact fun _ _ _ _ h => hinj h
  rw [he,selected_card S hz hinj] at hr
  have hresource := mul_le_mul_of_nonneg_left hr hprice
  have hcost : (∑ c : Charge D S,match c with
      | .inl n => if chargeOwner D S hz (.inl n) ∈ E.capIndices then Nj else N0
      | .inr p => if chargeOwner D S hz (.inr p) ∈ E.capIndices then Pj else P0)=
      (Fintype.card (NormalFace D S) : ℝ)*N0+
      (normalNumber S E hz : ℝ)*(Nj-N0)+
      2*(Fintype.card (PatchFace D S) : ℝ)*P0+
      (portNumber S E hz : ℝ)*(Pj-P0) := by
    rw [Fintype.sum_sum_type,binary_sum,binary_sum]
    simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,
      normalNumber,portNumber]
    ring
  rw [hcost] at hp
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hp
  change 1 ≤ (Fintype.card (NormalFace D S) : ℝ)*N0+
      (normalNumber S E hz : ℝ)*(Nj-N0)+
      2*(Fintype.card (PatchFace D S) : ℝ)*P0+
      (portNumber S E hz : ℝ)*(Pj-P0)+2*η+
      price*unused E (selectedUsedOwners D S hz)-price+
      price*((D.B : ℝ)-3-(Fintype.card (Charge D S) : ℝ)+
        (capNumber S E hz : ℝ))*(gapCap : ℝ)
  dsimp only [normalNumber,portNumber,capNumber] at *
  nlinarith only [hd,hp,hresource]

theorem normal_only_budget (hz : ShellNeighbors D S) (hq : D.outsideCentral.card=0)
    (hinj : Function.Injective (chargeOwner D S hz))
    (hpatch : Fintype.card (PatchFace D S)=0)
    {η k price N0 Nj : ℝ} (hprice : 0 ≤ price)
    (hd : 1 ≤ (∑ c : Charge D S,exactPhaseCharge D S hz (arcs E) η k c)+2*η)
    (hN0 : ∀ a ∈ physicalDomain U,pricedEnvelope .E U η a+price*a ≤ N0)
    (hNj : ∀ a ∈ physicalDomain U,
      pricedEnvelope .E U η a+price*resourceTerm (capNumber S E hz) a ≤ Nj) :
    1 ≤ (Fintype.card (NormalFace D S) : ℝ)*N0+
      (normalNumber S E hz : ℝ)*(Nj-N0)+2*η+
      price*(if capNumber S E hz=0 then (1/6 : ℝ) else 0)-price+
      price*((D.B : ℝ)-3-(Fintype.card (Charge D S) : ℝ)+
        (capNumber S E hz : ℝ))*(gapCap : ℝ) := by
  let cost : Charge D S → ℝ
    | .inl n => if chargeOwner D S hz (.inl n) ∈ E.capIndices then Nj else N0
    | .inr _ => 0
  have hpoint (c : Charge D S) :
      exactPhaseCharge D S hz (arcs E) η k c+
        price*endpoint E (selectedUsedOwners D S hz) (chargeOwner D S hz c) ≤ cost c := by
    cases c with
    | inl n => exact point_price S E hz (.inl n) hN0 hNj
    | inr p =>
      have hpos := Fintype.card_pos_iff.mpr (show Nonempty (PatchFace D S) from ⟨p.1⟩)
      omega
  have h := charge_ledger S E hz hq hinj
    (exactPhaseCharge D S hz (arcs E) η k) cost hprice hd hpoint
  have hcost : (∑ c : Charge D S,cost c)=
      (Fintype.card (NormalFace D S) : ℝ)*N0+
      (normalNumber S E hz : ℝ)*(Nj-N0) := by
    rw [Fintype.sum_sum_type]
    simp only [cost,Finset.sum_const_zero,add_zero]
    exact binary_sum _ N0 Nj
  rwa [hcost] at h

theorem port_only_cap_budget (hz : ShellNeighbors D S) (hq : D.outsideCentral.card=0)
    (hinj : Function.Injective (chargeOwner D S hz))
    (hn : normalNumber S E hz=0)
    (hports : ∀ p : PatchFace D S × Fin 2,chargeOwner D S hz (.inr p) ∈ E.capIndices)
    {η k price N0 : ℝ} (portCost : PatchFace D S × Fin 2 → ℝ)
    (hprice : 0 ≤ price)
    (hd : 1 ≤ (∑ c : Charge D S,exactPhaseCharge D S hz (arcs E) η k c)+2*η)
    (hN0 : ∀ a ∈ physicalDomain U,pricedEnvelope .E U η a+price*a ≤ N0)
    (hP : ∀ p : PatchFace D S × Fin 2,
      exactPort η k (arcs E (chargeOwner D S hz (.inr p)))+
        price*resourceTerm (capNumber S E hz)
          (arcs E (chargeOwner D S hz (.inr p))) ≤ portCost p) :
    1 ≤ (Fintype.card (NormalFace D S) : ℝ)*N0+
      (∑ p : PatchFace D S × Fin 2,portCost p)+2*η+
      price*(if capNumber S E hz=0 then (1/6 : ℝ) else 0)-price+
      price*((D.B : ℝ)-3-(Fintype.card (Charge D S) : ℝ)+
        (capNumber S E hz : ℝ))*(gapCap : ℝ) := by
  let cost : Charge D S → ℝ
    | .inl _ => N0
    | .inr p => portCost p
  have hpoint (c : Charge D S) :
      exactPhaseCharge D S hz (arcs E) η k c+
        price*endpoint E (selectedUsedOwners D S hz) (chargeOwner D S hz c) ≤ cost c := by
    cases c with
    | inl n =>
      have ho := normal_outside_of_zero S E hz hn n
      simpa only [exactPhaseCharge,cost,DiskCovering.N23.Lower.Residual.R1.CappedOwnerResource.endpoint,arcs,ite_eq_right ho] using
        hN0 _ (D.physical_arc (chargeOwner D S hz (.inl n)))
    | inr p =>
      change exactPort η k (arcs E (chargeOwner D S hz (.inr p)))+
        price*endpoint E (selectedUsedOwners D S hz) (chargeOwner D S hz (.inr p)) ≤ portCost p
      rw [endpoint_selected S E hz (.inr p) (hports p)]
      exact hP p
  have h := charge_ledger S E hz hq hinj
    (exactPhaseCharge D S hz (arcs E) η k) cost hprice hd hpoint
  have hcost : (∑ c : Charge D S,cost c)=
      (Fintype.card (NormalFace D S) : ℝ)*N0+
        ∑ p : PatchFace D S × Fin 2,portCost p := by
    rw [Fintype.sum_sum_type]
    simp only [cost,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rwa [hcost] at h

end
end DiskCovering.N23.Lower.Residual.R1.CappedDistinctBudget

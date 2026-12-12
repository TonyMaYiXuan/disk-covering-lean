module

public import DiskCovering.N23.Lower.Residual.R1.CappedRepeatedResource
public import DiskCovering.N23.Lower.Residual.R1.CappedDistinctBudget

@[expose] public section

/-! The four original-owner classes of a repeated capped star. A single
occurrence is erased; the remaining seven charges keep the actual
physical owner and its own endpoint footprint. -/

namespace DiskCovering.N23.Lower.Residual.R1.CappedMixedBudget
open Root (U gapCap)

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover Classification.StrictVoronoiCover.OriginEarStar DiskCovering.Energy.SupportCapacity
open DiskCovering.N23.Lower.Geometry.SharedEarPhase DiskCovering.N23.Lower.Residual.R1.CappedOwnerResource DiskCovering.N23.Lower.Residual.R1.CappedRepeatedResource
open scoped BigOperators Classical
noncomputable section

inductive Kind where
  | normal | port | far | shared
  deriving DecidableEq

instance : Fintype Kind where
  elems := {.normal, .port, .far, .shared}
  complete k := by cases k <;> decide +kernel

def farValue (α e a : ℝ) : ℝ :=
  α*exactPort e (8/125) a+(1-α)*DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal a

def sharedValue (d α e a : ℝ) : ℝ :=
  α*((2-d)*pricedEnvelope .E U e a+d*exactPort e (8/125) a)+
    (1-α)*basicCapacity .G U a

def value (d α e : ℝ) : Kind → ℝ → ℝ
  | .normal => pricedEnvelope .E U (α*e)
  | .port => exactPort (α*e) (8/125)
  | .far => farValue α e
  | .shared => sharedValue d α e

def count {ι : Type*} [DecidableEq ι] (s : Finset ι) (tag : ι → Kind) (k : Kind) : ℕ :=
  (s.filter (fun c => tag c=k)).card

def capCount {ι : Type*} [DecidableEq ι] (s : Finset ι) (tag : ι → Kind)
    (cap : ι → Prop) [DecidablePred cap] (k : Kind) : ℕ :=
  count (s.filter cap) tag k

theorem sum_kind (f : Kind → ℝ) :
    (∑ k : Kind,f k)=f .normal+f .port+f .far+f .shared := by
  have hu : (Finset.univ : Finset Kind)={.normal,.port,.far,.shared} := rfl
  rw [hu,Finset.sum_insert (by decide +kernel),Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel),Finset.sum_singleton]
  ring

theorem typed_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (tag : ι → Kind) (w : Kind → ℝ) :
    (∑ c ∈ s,w (tag c))=∑ k : Kind,(count s tag k : ℝ)*w k := by
  have he (c : ι) : w (tag c)=∑ k : Kind,if tag c=k then w k else 0 := by
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [←Finset.sum_filter]
  simp only [count,Finset.sum_const,nsmul_eq_mul]

theorem sum_counts {ι : Type*} [DecidableEq ι] (s : Finset ι) (tag : ι → Kind) :
    (∑ k : Kind,(count s tag k : ℝ))=(s.card : ℝ) := by
  have h := typed_sum s tag (fun _ => 1)
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using h.symm

theorem cap_count_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (tag : ι → Kind)
    (cap : ι → Prop) [DecidablePred cap] (k : Kind) :
    capCount s tag cap k ≤ count s tag k := by
  apply Finset.card_le_card
  intro c hc
  obtain ⟨hcap,htag⟩ := Finset.mem_filter.mp hc
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hcap).1,htag⟩

theorem cap_count_pos {ι : Type*} [DecidableEq ι] (s : Finset ι) (tag : ι → Kind)
    (cap : ι → Prop) [DecidablePred cap] {c : ι} (hc : c∈s) (hcap : cap c) :
    0 < capCount s tag cap (tag c) :=
  Finset.card_pos.mpr ⟨c,Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨hc,hcap⟩,rfl⟩⟩

theorem outside_count_lt {ι : Type*} [DecidableEq ι] (s : Finset ι) (tag : ι → Kind)
    (cap : ι → Prop) [DecidablePred cap] {c : ι} (hc : c∈s) (hcap : ¬cap c) :
    capCount s tag cap (tag c) < count s tag (tag c) := by
  have hmem : c ∈ s.filter (fun a => tag a=tag c) := Finset.mem_filter.mpr ⟨hc,rfl⟩
  have hsub : (s.filter cap).filter (fun a => tag a=tag c) ⊆
      (s.filter (fun a => tag a=tag c)).erase c := by
    intro a ha
    obtain ⟨hcap',htag⟩ := Finset.mem_filter.mp ha
    obtain ⟨has,hacap⟩ := Finset.mem_filter.mp hcap'
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_filter.mpr ⟨has,htag⟩⟩
    intro he
    subst a
    exact hcap hacap
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hmem] at hle
  have hpos := Finset.card_pos.mpr ⟨c,hmem⟩
  change capCount s tag cap (tag c) ≤ count s tag (tag c)-1 at hle
  change 0 < count s tag (tag c) at hpos
  omega

theorem cost_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (tag : ι → Kind)
    (cap : ι → Prop) [DecidablePred cap] (lo hi : Kind → ℝ) :
    (∑ c ∈ s,if cap c then hi (tag c) else lo (tag c))=
      (∑ k : Kind, ((count s tag k : ℝ)*lo k+
        (capCount s tag cap k : ℝ)*(hi k-lo k))) := by
  have he (c : ι) : (if cap c then hi (tag c) else lo (tag c))=
      lo (tag c)+(if cap c then hi (tag c)-lo (tag c) else 0) := by
    by_cases hc : cap c <;> simp [hc]
  have hlo := typed_sum s tag lo
  have hhi := typed_sum (s.filter cap) tag (fun k => hi k-lo k)
  simp_rw [he]
  rw [Finset.sum_add_distrib,←Finset.sum_filter,hlo,hhi,
    ←Finset.sum_add_distrib]
  rfl

variable (D : StrictVoronoiCover) (S : OriginStar D) (hz : ShellNeighbors D S) (E : D.B14Ear)

def isCap (c : Charge D S) : Prop := chargeOwner D S hz c ∈ E.capIndices

theorem cap_counts_sum (hs : D.centralShell.card=8) (hq : D.outsideCentral.card=0)
    {c d : Charge D S} (hne : c ≠ d)
    (he : chargeOwner D S hz c=chargeOwner D S hz d) (tag : Charge D S → Kind) :
    (∑ k : Kind,(capCount (retained D S d) tag (isCap D S hz E) k : ℝ))=
      (((owners D S hz d) ∩ E.capIndices).card : ℝ) := by
  have hr := b14_selected_repeat_count_le_one D S E.boundary hs hq hz
  have hinj := retained_injective D S hz hr hne he
  have himage : ((retained D S d).filter (isCap D S hz E)).image (chargeOwner D S hz)=
      owners D S hz d ∩ E.capIndices := by
    ext o
    simp only [owners,isCap,Finset.mem_image,Finset.mem_filter,Finset.mem_inter]
    constructor
    · rintro ⟨a,⟨ha,hcap⟩,rfl⟩
      exact ⟨⟨a,ha,rfl⟩,hcap⟩
    · rintro ⟨⟨a,ha,rfl⟩,hcap⟩
      exact ⟨a,⟨ha,hcap⟩,rfl⟩
  change (∑ k : Kind,(count ((retained D S d).filter (isCap D S hz E)) tag k : ℝ))=_
  have hfilter : Set.InjOn (chargeOwner D S hz)
      ((retained D S d).filter (isCap D S hz E)) := by
    intro a ha b hb hab
    exact hinj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
  rw [sum_counts,←himage,Finset.card_image_iff.mpr hfilter]

theorem point_price {c d : Charge D S} (hc : c ∈ retained D S d)
    {f : ℝ → ℝ} {price lo hi : ℝ}
    (h0 : ∀ a ∈ physicalDomain U,f a+price*a ≤ lo)
    (h1 : ∀ a ∈ physicalDomain U,f a+price*DiskCovering.N23.Lower.Residual.R1.CappedDistinctBudget.resourceTerm
      ((owners D S hz d ∩ E.capIndices).card) a ≤ hi) :
    f (arcs E (chargeOwner D S hz c))+
      price*endpoint E (owners D S hz d) (chargeOwner D S hz c) ≤
      if isCap D S hz E c then hi else lo := by
  by_cases ho : isCap D S hz E c
  · rw [ite_eq_left ho]
    change chargeOwner D S hz c ∈ E.capIndices at ho
    have hused : chargeOwner D S hz c ∈ owners D S hz d :=
      Finset.mem_image.mpr ⟨c,hc,rfl⟩
    have hj : (owners D S hz d ∩ E.capIndices).card ≠ 0 := by
      intro hzero
      have hempty := Finset.card_eq_zero.mp hzero
      exact Finset.notMem_empty _
        (hempty ▸ Finset.mem_inter.mpr ⟨hused,ho⟩)
    simpa only [DiskCovering.N23.Lower.Residual.R1.CappedOwnerResource.endpoint,arcs,ite_eq_left ho,DiskCovering.N23.Lower.Residual.R1.CappedDistinctBudget.resourceTerm,ite_eq_right hj]
      using h1 _ (arcs_physical E (chargeOwner D S hz c))
  · rw [ite_eq_right ho]
    change chargeOwner D S hz c ∉ E.capIndices at ho
    simpa only [DiskCovering.N23.Lower.Residual.R1.CappedOwnerResource.endpoint,arcs,ite_eq_right ho] using h0 _ (D.physical_arc _)

theorem endpoint_cap {c d : Charge D S} (hc : c∈retained D S d)
    (ho : isCap D S hz E c) :
    endpoint E (owners D S hz d) (chargeOwner D S hz c)=
      DiskCovering.N23.Lower.Residual.R1.CappedDistinctBudget.resourceTerm ((owners D S hz d ∩ E.capIndices).card)
        (arcs E (chargeOwner D S hz c)) := by
  change chargeOwner D S hz c ∈ E.capIndices at ho
  have hused : chargeOwner D S hz c ∈ owners D S hz d :=
    Finset.mem_image.mpr ⟨c,hc,rfl⟩
  have hj : (owners D S hz d ∩ E.capIndices).card ≠ 0 := by
    intro hzero
    have hempty := Finset.card_eq_zero.mp hzero
    exact Finset.notMem_empty _ (hempty ▸ Finset.mem_inter.mpr ⟨hused,ho⟩)
  simp only [DiskCovering.N23.Lower.Residual.R1.CappedOwnerResource.endpoint,arcs,ite_eq_left ho,DiskCovering.N23.Lower.Residual.R1.CappedDistinctBudget.resourceTerm,ite_eq_right hj]

theorem typed_budget (hs : D.centralShell.card=8) (hq : D.outsideCentral.card=0)
    (hfull : Fintype.card (Charge D S)=8)
    {c d : Charge D S} (hne : c ≠ d)
    (he : chargeOwner D S hz c=chargeOwner D S hz d)
    (tag : Charge D S → Kind) {earCount α e price : ℝ} (lo hi : Kind → ℝ)
    (hp : 0 ≤ price)
    (hdemand : 1 ≤ (∑ a ∈ retained D S d,
      value earCount α e (tag a) (arcs E (chargeOwner D S hz a)))+2*(α*e))
    (hpoint : ∀ a ∈ retained D S d,
      value earCount α e (tag a) (arcs E (chargeOwner D S hz a))+
        price*endpoint E (owners D S hz d) (chargeOwner D S hz a) ≤
          if isCap D S hz E a then hi (tag a) else lo (tag a)) :
    1 ≤ (∑ k : Kind, ((count (retained D S d) tag k : ℝ)*lo k+
        (capCount (retained D S d) tag (isCap D S hz E) k : ℝ)*(hi k-lo k)))+
      2*(α*e)+price*unused E (owners D S hz d)+
      price*((4+(((owners D S hz d) ∩ E.capIndices).card : ℝ))*(gapCap : ℝ)-1) := by
  have h := charge_ledger_erase D S hz E hs hq hfull hne he
    (fun a => value earCount α e (tag a) (arcs E (chargeOwner D S hz a)))
    (fun a => if isCap D S hz E a then hi (tag a) else lo (tag a)) hp hdemand hpoint
  rwa [cost_sum] at h

theorem typed_budget_prices (hs : D.centralShell.card=8) (hq : D.outsideCentral.card=0)
    (hfull : Fintype.card (Charge D S)=8)
    {c d : Charge D S} (hne : c≠d)
    (he : chargeOwner D S hz c=chargeOwner D S hz d)
    (tag : Charge D S → Kind) {earCount α e price : ℝ} (lo hi : Kind → ℝ)
    (hp : 0 ≤ price)
    (hdemand : 1 ≤ (∑ a ∈ retained D S d,
      value earCount α e (tag a) (arcs E (chargeOwner D S hz a)))+2*(α*e))
    (h0 : ∀ k,capCount (retained D S d) tag (isCap D S hz E) k <
      count (retained D S d) tag k → ∀ a∈physicalDomain U,
        value earCount α e k a+price*a ≤ lo k)
    (h1 : ∀ k,0 < capCount (retained D S d) tag (isCap D S hz E) k →
      ∀ a∈physicalDomain U,value earCount α e k a+
        price*DiskCovering.N23.Lower.Residual.R1.CappedDistinctBudget.resourceTerm ((owners D S hz d ∩ E.capIndices).card) a ≤ hi k) :
    1 ≤ (∑ k : Kind, ((count (retained D S d) tag k : ℝ)*lo k+
        (capCount (retained D S d) tag (isCap D S hz E) k : ℝ)*(hi k-lo k)))+
      2*(α*e)+price*unused E (owners D S hz d)+
      price*((4+(((owners D S hz d) ∩ E.capIndices).card : ℝ))*(gapCap : ℝ)-1) := by
  apply typed_budget D S hz E hs hq hfull hne he tag lo hi hp hdemand
  intro a ha
  by_cases ho : isCap D S hz E a
  · rw [ite_eq_left ho,endpoint_cap D S hz E ha ho]
    exact h1 (tag a) (cap_count_pos _ tag _ ha ho) _ (arcs_physical E _)
  · rw [ite_eq_right ho]
    have hprice := h0 (tag a) (outside_count_lt _ tag _ ha ho)
      ((DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz a)) (D.physical_arc (chargeOwner D S hz a))
    change chargeOwner D S hz a ∉ E.capIndices at ho
    simpa only [DiskCovering.N23.Lower.Residual.R1.CappedOwnerResource.endpoint,arcs,ite_eq_right ho] using hprice

end
end DiskCovering.N23.Lower.Residual.R1.CappedMixedBudget

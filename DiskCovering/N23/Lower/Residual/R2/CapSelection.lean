module

public import DiskCovering.N23.Lower.Residual.R2.LowDegree
public import DiskCovering.N23.Lower.Classification.SharedShadowCapacity
public import DiskCovering.N23.Lower.Classification.SharedShadowResource
public import DiskCovering.N23.Lower.Classification.OneCapEndpointGeometry
public import DiskCovering.N23.Lower.Geometry.SharedShadowCapPrice

@[expose] public section

/-! Every short cap of an actual six-root B15 star has both base
endpoints among the seven distinct rim supporters. The three original
cap arcs are charged once, including the actual unselected cap tip. -/
namespace DiskCovering.N23.Lower.Residual.R2
open Root (U gapCap)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover
open Classification.StrictVoronoiCover.OriginEarStar
open Classification.B15ShortEars
open Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section

theorem degree_six_face_counts (D : StrictVoronoiCover) (S : OriginStar D)
    (hB : D.B = 15) (hd : D.rootDegree = 6) :
    Fintype.card (NormalFace D S) = 5 ∧ Fintype.card (PatchFace D S) = 1 := by
  rcases b15_full_charge_face_counts D S hB with h | h | h | h
  · omega
  · omega
  · exact h.2
  · omega

theorem degree_six_unselected_cap_excludes (D : StrictVoronoiCover) (S : OriginStar D)
    (hB : D.B = 15) (hd : D.rootDegree = 6) (hz : ShellNeighbors D S)
    {a : Fin D.B} (ha : a ∈ D.shortEarStarts)
    (hempty : shadowCapCharges D S hz (window a) = ∅) : False := by
  have hcounts := degree_six_face_counts D S hB hd
  have hcard := b15_charge_card D S hB
  have hk : (window a).card = 3 := by
    rw [←Classification.B15Caps.short_window_eq,D.ownerArcBlock_card hB a 3 (by omega)]
  have hdis : Disjoint (Finset.univ.image (chargeOwner D S hz)) (window a) := by
    apply Finset.disjoint_left.mpr
    intro o ho how
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp ho
    have hc : c ∈ shadowCapCharges D S hz (window a) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,how⟩
    rw [hempty] at hc
    exact Finset.notMem_empty _ hc
  have hdemand := shadow_demand_at D S hz (b15_all_patches_short D S hB hz)
    (Energy.Analytic.RadialStrictVoronoiCover.arc D) D.physical_arc D.owner_radius_lower
  have hres := shadow_resource_budget D S hz (D.b15_support_injective hB)
    Finset.univ (window a) hdis (shadowValue D S hz (Energy.Analytic.RadialStrictVoronoiCover.arc D)) (shadowCost D S)
    (price:=1) (remainder:=0) (by norm_num) (by simpa using hdemand)
    (by intro c _;simpa using shadow_value_affine D S hz (Energy.Analytic.RadialStrictVoronoiCover.arc D) D.physical_arc c)
  have hcap := D.short_ear_block_short hB ha
  simp only [shadow_cost_sum D S,hcounts.1,hcounts.2,hB,hk,Finset.card_univ,hcard] at hres
  simp only [Finset.sdiff_self,Finset.sum_empty] at hres
  norm_num [gapCap] at hres
  linarith only [hres,hcap]

theorem degree_six_single_selected_cap_excludes (D : StrictVoronoiCover)
    (S : OriginStar D) (hB : D.B = 15) (hd : D.rootDegree = 6)
    (hz : ShellNeighbors D S) {a : Fin D.B} (ha : a ∈ D.shortEarStarts)
    (hsmall : (shadowCapCharges D S hz (window a)).card ≤ 1)
    (c₀ : Charge D S) (hc₀ : c₀ ∈ shadowCapCharges D S hz (window a)) : False := by
  have hq := (D.fifteen_owner_central_counts hB).2.2
  have hcounts := degree_six_face_counts D S hB hd
  have hcard := b15_charge_card D S hB
  have hinj : Function.Injective (chargeOwner D S hz) :=
    (D.b15_support_injective hB).comp (chargeEdge_injective D S hz)
  have hk : (window a).card = 3 := by
    rw [←Classification.B15Caps.short_window_eq,D.ownerArcBlock_card hB a 3 (by omega)]
  have huniq (c : Charge D S) (hc : c ∈ shadowCapCharges D S hz (window a)) : c = c₀ :=
    Finset.card_le_one.mp hsmall c hc c₀ hc₀
  have hends : chargeOwner D S hz c₀ = a ∨ chargeOwner D S hz c₀ = advance a 2 := by
    have hw := (Finset.mem_filter.mp hc₀).2
    have htip : chargeOwner D S hz c₀ ≠ advance a 1 :=
      D.short_ear_tip_not_support hq ha (chargeEdge D S hz c₀)
    have he : window a = {a,advance a 1,advance a 2} := by
      simp only [window,advance,Function.iterate_succ_apply',Function.iterate_zero_apply]
    rw [he] at hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with h | h | h
    · exact Or.inl h
    · exact (htip h).elim
    · exact Or.inr h
  let arcs : Fin D.B → ℝ := fun o =>
    if o = chargeOwner D S hz c₀ then D.ownerFootprint o else (Energy.Analytic.RadialStrictVoronoiCover.arc D) o
  have harcs (o : Fin D.B) : arcs o ∈ physicalDomain U := by
    dsimp only [arcs]
    split_ifs
    · exact D.ownerFootprint_physical o
    · exact D.physical_arc o
  have hrad (o : Fin D.B) :
      U*radialT U (arcs o) ≤ length (D.center (D.boundary.owner o)) := by
    dsimp only [arcs]
    split_ifs
    · exact D.ownerFootprint_radial o
    · exact D.owner_radius_lower o
  have hdis : Disjoint ((Finset.univ.erase c₀).image (chargeOwner D S hz)) (window a) := by
    apply Finset.disjoint_left.mpr
    intro o ho hw
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp ho
    exact (Finset.mem_erase.mp hc).1 (huniq c (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩))
  have hpoint (c : Charge D S) (hc : c ∈ Finset.univ.erase c₀) :
      shadowValue D S hz arcs c+1*(Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c) ≤ shadowCost D S c := by
    have hne : chargeOwner D S hz c ≠ chargeOwner D S hz c₀ :=
      fun he => (Finset.mem_erase.mp hc).1 (hinj he)
    have he : arcs (chargeOwner D S hz c) = (Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c) := ite_eq_right hne
    have hh := shadow_value_affine D S hz arcs harcs c
    simpa only [he,one_mul] using hh
  have hdemand := shadow_demand_at D S hz (b15_all_patches_short D S hB hz) arcs harcs hrad
  have hres := shadow_resource_budget D S hz (D.b15_support_injective hB)
    (Finset.univ.erase c₀) (window a) hdis (shadowValue D S hz arcs) (shadowCost D S)
    (price:=1) (remainder:=0) (by norm_num) (by simpa using hdemand) hpoint
  have hcomp : (Finset.univ : Finset (Charge D S))\Finset.univ.erase c₀ = {c₀} := by
    ext c
    simp
  have hcost := Finset.sum_erase_add (Finset.univ : Finset (Charge D S))
    (shadowCost D S) (Finset.mem_univ c₀)
  rw [shadow_cost_sum D S,hcounts.1,hcounts.2] at hcost
  have hsize : (Finset.univ.erase c₀ : Finset (Charge D S)).card = 6 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c₀),Finset.card_univ,hcard]
  simp only [hcomp,Finset.sum_singleton,hB,hsize,hk] at hres
  have hcap := D.b15_short_cap_one_endpoint_allowance hB ha hends
  have harc₀ : arcs (chargeOwner D S hz c₀) = D.ownerFootprint (chargeOwner D S hz c₀) :=
    ite_eq_left rfl
  cases c₀ with
  | inl f =>
    have hn := DiskCovering.N23.Lower.Geometry.SharedShadowCapPrice.normal_allowance
      (D.ownerFootprint_physical (chargeOwner D S hz (.inl f)))
    have hval : shadowValue D S hz arcs (.inl f)+
        (∑ o ∈ window a,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o) ≤ (31081/100000 : ℝ) := by
      change DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal (arcs _)+_ ≤ _
      rw [harc₀]
      linarith only [hn,hcap]
    change (∑ c ∈ Finset.univ.erase (Sum.inl f : Charge D S), shadowCost D S c) +
      2063 / 10000 = _ at hcost
    norm_num only [Nat.cast_ofNat, Nat.cast_one] at hcost
    have hb := DiskCovering.N23.Lower.Geometry.SharedShadowCapPrice.normal_budget
    norm_num only [Nat.cast_ofNat,one_mul,add_zero] at hres
    nlinarith only [hres,hcost,hval,hb]
  | inr p =>
    have hp := DiskCovering.N23.Lower.Geometry.SharedShadowCapPrice.port_allowance
      (D.ownerFootprint_physical (chargeOwner D S hz (.inr p)))
    have hval : shadowValue D S hz arcs (.inr p)+
        (∑ o ∈ window a,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o) ≤ (187/625 : ℝ) := by
      change DiskCovering.N23.Lower.Geometry.SharedEarShadow.port (arcs _)+_ ≤ _
      rw [harc₀]
      linarith only [hp,hcap]
    change (∑ c ∈ Finset.univ.erase (Sum.inr p : Charge D S), shadowCost D S c) +
      73 / 400 = _ at hcost
    norm_num only [Nat.cast_ofNat, Nat.cast_one] at hcost
    have hb := DiskCovering.N23.Lower.Geometry.SharedShadowCapPrice.port_budget
    norm_num only [Nat.cast_ofNat,one_mul,add_zero] at hres
    nlinarith only [hres,hcost,hval,hb]

theorem degree_six_two_selected_cap (D : StrictVoronoiCover) (S : OriginStar D)
    (hB : D.B = 15) (hd : D.rootDegree = 6) (hz : ShellNeighbors D S)
    {a : Fin D.B} (ha : a ∈ D.shortEarStarts) :
    1 < (shadowCapCharges D S hz (window a)).card := by
  by_contra! hsmall
  by_cases hempty : shadowCapCharges D S hz (window a) = ∅
  · exact degree_six_unselected_cap_excludes D S hB hd hz ha hempty
  · obtain ⟨c,hc⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    exact degree_six_single_selected_cap_excludes D S hB hd hz ha hsmall c hc

theorem degree_six_cap_endpoints_selected (D : StrictVoronoiCover) (S : OriginStar D)
    (hB : D.B = 15) (hd : D.rootDegree = 6) (hz : ShellNeighbors D S)
    {a : Fin D.B} (ha : a ∈ D.shortEarStarts) :
    a ∈ Finset.univ.image (chargeOwner D S hz) ∧
      advance a 2 ∈ Finset.univ.image (chargeOwner D S hz) := by
  have hselected : ∀ o∈Finset.univ.image (chargeOwner D S hz), ∃ i,D.supportOwner i=o := by
    intro o ho
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp ho
    exact ⟨chargeEdge D S hz c,rfl⟩
  apply D.short_ear_two_selected_endpoints (D.fifteen_owner_central_counts hB).2.2
    (Finset.univ.image (chargeOwner D S hz)) hselected ha
  have h := degree_six_two_selected_cap D S hB hd hz ha
  rwa [shadow_cap_card D S hz (D.b15_support_injective hB)] at h

end
end DiskCovering.N23.Lower.Residual.R2

module

public import DiskCovering.N23.Lower.Residual.R2.CapStructure
public import DiskCovering.N23.Lower.Classification.SharedPhaseResource
public import DiskCovering.N23.Lower.Geometry.SharedCapPhasePrice

@[expose] public section

/-! Exact resource accounting for one or two original cap windows.
All selected cap owners use their own full footprint. The original
three-owner or six-owner mass is retained before any angular price. -/
namespace DiskCovering.N23.Lower.Residual.R2
open Root (U gapCap)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover
open Classification.StrictVoronoiCover.OriginEarStar Classification.B15ShortEars
open Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section

variable (D : StrictVoronoiCover) (S : OriginStar D)

def capArcs (K : Finset (Fin D.B)) (o : Fin D.B) : ℝ :=
  if o ∈ K then D.ownerFootprint o else (Energy.Analytic.RadialStrictVoronoiCover.arc D) o

def capResource (hz : ShellNeighbors D S) (K : Finset (Fin D.B)) (c : Charge D S) : ℝ :=
  if chargeOwner D S hz c ∈ K then
    DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap (D.ownerFootprint (chargeOwner D S hz c))
  else (Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c)

def normalCapCharges (hz : ShellNeighbors D S) (K : Finset (Fin D.B)) :
    Finset (NormalFace D S) :=
  Finset.univ.filter (fun f => chargeOwner D S hz (.inl f) ∈ K)

def portCapCharges (hz : ShellNeighbors D S) (K : Finset (Fin D.B)) :
    Finset (PatchFace D S × Fin 2) :=
  Finset.univ.filter (fun p => chargeOwner D S hz (.inr p) ∈ K)

theorem cap_arcs_physical (K : Finset (Fin D.B)) (o : Fin D.B) :
    capArcs D K o ∈ physicalDomain U := by
  unfold capArcs
  split_ifs
  · exact D.ownerFootprint_physical o
  · exact D.physical_arc o

theorem cap_arcs_radial (K : Finset (Fin D.B)) (o : Fin D.B) :
    U*radialT U (capArcs D K o) ≤ length (D.center (D.boundary.owner o)) := by
  unfold capArcs
  split_ifs
  · exact D.ownerFootprint_radial o
  · exact D.owner_radius_lower o

theorem cap_resource_outside (hz : ShellNeighbors D S) (K : Finset (Fin D.B))
    (c : Charge D S) (hc : c ∈ shadowOutsideCharges D S hz K) :
    capResource D S hz K c = (Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c) := by
  apply ite_eq_right
  intro ho
  exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho⟩)

theorem selected_cap_image (hB : D.B = 15) (hz : ShellNeighbors D S)
    {a : Fin D.B} (ha : a ∈ D.shortEarStarts) :
    (shadowCapCharges D S hz (window a)).image (chargeOwner D S hz) = {a,advance a 2} := by
  have hq := (D.fifteen_owner_central_counts hB).2.2
  have hsel (i : Fin D.centralBoundary.size) :
      D.supportOwner i ∈ Finset.univ.image (chargeOwner D S hz) := by
    obtain ⟨c,hc⟩ := (b15_chargeEdge_bijective D S hB hz).2 i
    exact Finset.mem_image.mpr ⟨c,Finset.mem_univ _,congrArg D.supportOwner hc⟩
  obtain ⟨i,_,hpair⟩ := short_cap_support_pair D hB ha
  have hw : window a = {a,advance a 1,advance a 2} := by
    simp only [window,advance,Function.iterate_succ_apply',Function.iterate_zero_apply]
  rw [shadow_cap_image]
  ext o
  constructor
  · intro ho
    obtain ⟨hs,hw'⟩ := Finset.mem_inter.mp ho
    obtain ⟨c,_,hc⟩ := Finset.mem_image.mp hs
    have ht : o ≠ advance a 1 := fun he =>
      D.short_ear_tip_not_support hq ha (chargeEdge D S hz c) (hc.trans he)
    rw [hw] at hw'
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw' ⊢
    rcases hw' with h | h | h
    · exact Or.inl h
    · exact (ht h).elim
    · exact Or.inr h
  · intro ho
    have hs : o ∈ Finset.univ.image (chargeOwner D S hz) := by
      rw [hpair] at ho
      simp only [Finset.mem_insert,Finset.mem_singleton] at ho
      rcases ho with rfl | rfl <;> exact hsel _
    apply Finset.mem_inter.mpr ⟨hs,?_⟩
    rw [hw]
    simp only [Finset.mem_insert,Finset.mem_singleton] at ho ⊢
    tauto

theorem selected_cap_card (hB : D.B = 15) (hz : ShellNeighbors D S)
    {a : Fin D.B} (ha : a ∈ D.shortEarStarts) :
    (shadowCapCharges D S hz (window a)).card = 2 := by
  have hi : Function.Injective (chargeOwner D S hz) :=
    (D.b15_support_injective hB).comp (chargeEdge_injective D S hz)
  have hne := (Classification.B15LongCaps.middle_distinct_check
    ⟨D.B,by have h := D.boundary_le_fifteen;omega⟩ hB a).1
  rw [←Finset.card_image_of_injective _ hi,selected_cap_image D S hB hz ha,
    Finset.card_pair hne]

theorem selected_cap_sum (hB : D.B = 15) (hz : ShellNeighbors D S)
    {a : Fin D.B} (ha : a ∈ D.shortEarStarts) (f : Fin D.B → ℝ) :
    (∑ c ∈ shadowCapCharges D S hz (window a),f (chargeOwner D S hz c)) =
      f a+f (advance a 2) := by
  have hi : Function.Injective (chargeOwner D S hz) :=
    (D.b15_support_injective hB).comp (chargeEdge_injective D S hz)
  have hne := (Classification.B15LongCaps.middle_distinct_check
    ⟨D.B,by have h := D.boundary_le_fifteen;omega⟩ hB a).1
  rw [←Finset.sum_image]
  · rw [selected_cap_image D S hB hz ha,Finset.sum_pair hne]
  · exact fun _ _ _ _ h => hi h

theorem cap_resource_window (hB : D.B = 15) (hz : ShellNeighbors D S)
    {a : Fin D.B} (ha : a ∈ D.shortEarStarts) (K : Finset (Fin D.B))
    (hsub : window a ⊆ K) :
    (∑ o ∈ window a,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o) ≤
      ∑ c ∈ shadowCapCharges D S hz (window a),capResource D S hz K c := by
  have he : (∑ c ∈ shadowCapCharges D S hz (window a),capResource D S hz K c) =
      (∑ c ∈ shadowCapCharges D S hz (window a),
        DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap (D.ownerFootprint (chargeOwner D S hz c))) := by
    apply Finset.sum_congr rfl
    intro c hc
    exact ite_eq_left (hsub (Finset.mem_filter.mp hc).2)
  rw [he, selected_cap_sum D S hB hz ha
    (fun o => DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap (D.ownerFootprint o))]
  have h := D.b15_owner_block_endpoint_allowance hB a 3 (Or.inl rfl)
    (D.short_ear_base_adjacent hB ha)
  norm_num only [show 3-1 = (2 : ℕ) by decide] at h
  rw [Classification.B15Caps.short_window_eq] at h
  simpa only [DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap_eq,ownerEndpointAllowance,
    ownerFootprint,DiskCovering.N23.Lower.Geometry.CapEndpointGeometry.endpointAllowance] using h

theorem cap_resource_single (hB : D.B = 15) (hz : ShellNeighbors D S)
    {a : Fin D.B} (ha : a ∈ D.shortEarStarts) :
    1-7*(gapCap : ℝ) ≤ ∑ c : Charge D S,capResource D S hz (window a) c := by
  have h := shadow_mapped_resource D S hz (D.b15_support_injective hB) (window a)
    (capResource D S hz (window a)) (cap_resource_outside D S hz (window a))
    (cap_resource_window D S hB hz ha (window a) (fun _ h => h))
  have hk : (window a).card = 3 := by
    rw [←Classification.B15Caps.short_window_eq,D.ownerArcBlock_card hB a 3 (by omega)]
  have hout := shadow_outside_card D S hz (window a)
  rw [selected_cap_card D S hB hz ha,b15_charge_card D S hB] at hout
  have hcount : (shadowOutsideCharges D S hz (window a)).card = 5 := by omega
  norm_num only [hB,hcount,hk,Nat.cast_ofNat] at h
  exact h

theorem cap_charges_union (hz : ShellNeighbors D S) (K L : Finset (Fin D.B)) :
    shadowCapCharges D S hz (K∪L) =
      shadowCapCharges D S hz K∪shadowCapCharges D S hz L := by
  ext c
  simp only [shadowCapCharges,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]

theorem cap_charges_disjoint (hz : ShellNeighbors D S) {K L : Finset (Fin D.B)}
    (hdis : Disjoint K L) :
    Disjoint (shadowCapCharges D S hz K) (shadowCapCharges D S hz L) := by
  apply Finset.disjoint_left.mpr
  intro c hc hd
  exact Finset.disjoint_left.mp hdis (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hd).2

theorem selected_double_cap_card (hB : D.B = 15) (hz : ShellNeighbors D S)
    {a b : Fin D.B} (ha : a ∈ D.shortEarStarts) (hb : b ∈ D.shortEarStarts)
    (hdis : Disjoint (window a) (window b)) :
    (shadowCapCharges D S hz (window a∪window b)).card = 4 := by
  rw [cap_charges_union D S hz,Finset.card_union_of_disjoint (cap_charges_disjoint D S hz hdis),
    selected_cap_card D S hB hz ha,selected_cap_card D S hB hz hb]

theorem cap_resource_double (hB : D.B = 15) (hz : ShellNeighbors D S)
    {a b : Fin D.B} (ha : a ∈ D.shortEarStarts) (hb : b ∈ D.shortEarStarts)
    (hdis : Disjoint (window a) (window b)) :
    1-6*(gapCap : ℝ) ≤
      ∑ c : Charge D S,capResource D S hz (window a∪window b) c := by
  let K := window a∪window b
  have hcap : (∑ o ∈ K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o) ≤
      ∑ c ∈ shadowCapCharges D S hz K,capResource D S hz K c := by
    have ha' := cap_resource_window D S hB hz ha K Finset.subset_union_left
    have hb' := cap_resource_window D S hB hz hb K Finset.subset_union_right
    dsimp only [K] at *
    rw [Finset.sum_union hdis,cap_charges_union D S hz,
      Finset.sum_union (cap_charges_disjoint D S hz hdis)]
    exact add_le_add ha' hb'
  have h := shadow_mapped_resource D S hz (D.b15_support_injective hB) K
    (capResource D S hz K) (cap_resource_outside D S hz K) hcap
  have hka : (window a).card = 3 := by
    rw [←Classification.B15Caps.short_window_eq,D.ownerArcBlock_card hB a 3 (by omega)]
  have hkb : (window b).card = 3 := by
    rw [←Classification.B15Caps.short_window_eq,D.ownerArcBlock_card hB b 3 (by omega)]
  have hk : K.card = 6 := by
    dsimp only [K]
    rw [Finset.card_union_of_disjoint hdis,hka,hkb]
  have hout := shadow_outside_card D S hz K
  have hin : (shadowCapCharges D S hz K).card = 4 := selected_double_cap_card D S hB hz ha hb hdis
  rw [hin,b15_charge_card D S hB] at hout
  have hcount : (shadowOutsideCharges D S hz K).card = 3 := by omega
  norm_num only [hB,hcount,hk,Nat.cast_ofNat] at h
  exact h

theorem cap_packet_sum (hz : ShellNeighbors D S) (K : Finset (Fin D.B))
    (normal port : ℝ) :
    (∑ c ∈ shadowCapCharges D S hz K,packetCost D S normal port c) =
      ((normalCapCharges D S hz K).card : ℝ)*normal+
      ((portCapCharges D S hz K).card : ℝ)*port := by
  rw [shadowCapCharges,Finset.sum_filter,Fintype.sum_sum_type]
  change (∑ f : NormalFace D S,if chargeOwner D S hz (.inl f) ∈ K then normal else 0)+
      (∑ p : PatchFace D S × Fin 2,if chargeOwner D S hz (.inr p) ∈ K then port else 0) = _
  rw [←Finset.sum_filter,←Finset.sum_filter]
  simp only [normalCapCharges,portCapCharges,Finset.sum_const,nsmul_eq_mul]

theorem cap_packet_card (hz : ShellNeighbors D S) (K : Finset (Fin D.B)) :
    (normalCapCharges D S hz K).card+(portCapCharges D S hz K).card =
      (shadowCapCharges D S hz K).card := by
  have h := cap_packet_sum D S hz K 1 1
  have hone (c : Charge D S) : packetCost D S 1 1 c = 1 := by cases c <;> rfl
  simp only [hone,Finset.sum_const,nsmul_eq_mul,mul_one] at h
  exact_mod_cast h.symm

theorem cap_cost_sum (hz : ShellNeighbors D S) (K : Finset (Fin D.B))
    (normal port capNormal capPort : ℝ) :
    (∑ c : Charge D S,if c ∈ shadowCapCharges D S hz K then
      packetCost D S capNormal capPort c else packetCost D S normal port c) =
      (Fintype.card (NormalFace D S) : ℝ)*normal+
      2*(Fintype.card (PatchFace D S) : ℝ)*port+
      ((normalCapCharges D S hz K).card : ℝ)*(capNormal-normal)+
      ((portCapCharges D S hz K).card : ℝ)*(capPort-port) := by
  have hp (c : Charge D S) :
      (if c ∈ shadowCapCharges D S hz K then packetCost D S capNormal capPort c
        else packetCost D S normal port c) = packetCost D S normal port c+
      (if c ∈ shadowCapCharges D S hz K then
        packetCost D S (capNormal-normal) (capPort-port) c else 0) := by
    cases c <;> split_ifs <;> simp only [packetCost] <;> ring
  simp_rw [hp]
  rw [Finset.sum_add_distrib,packet_cost_sum D S,←Finset.sum_filter]
  have he : (Finset.univ : Finset (Charge D S)).filter
      (fun c => c ∈ shadowCapCharges D S hz K) = shadowCapCharges D S hz K := by
    ext c
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rw [he,cap_packet_sum D S]
  ring

end
end DiskCovering.N23.Lower.Residual.R2

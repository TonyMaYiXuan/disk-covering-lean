module

public import DiskCovering.N23.Lower.Classification.R1OwnerBudget
public import DiskCovering.N23.Lower.Classification.R1EarEnergy
public import DiskCovering.N23.Lower.Classification.B15Caps

@[expose] public section

/-! Low-degree origin stars with an unselected original short cap.
The argument keeps both ports of every actual patch face. The selected
owner fibers, rather than a no-patch grouping, account for repetition.
With no repeated selected owner, a disjoint three-owner cap removes its
entire deficit from the resource budget. Existing scalar prices then
exclude at most six charges, and also seven charges with one patch.
No new scalar certificate, finite catalogue or native gate is used. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity DiskCovering.N23.Lower.Classification.B15ShortEars
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

theorem selectedRepeatDeficit_eq_zero (hz : ShellNeighbors D S)
    (hr : (selectedRepeatedOwners D S hz).card=0) :
    selectedRepeatDeficit D S hz=0 := by
  have he : selectedRepeatedOwners D S hz=∅ := Finset.card_eq_zero.mp hr
  simp only [selectedRepeatDeficit,he,Finset.sum_empty]

/-- Every omitted original owner has a nonnegative deficit. In particular
a cap disjoint from the selected owners can be removed as a whole. -/
theorem used_deficit_disjoint_bound (hz : ShellNeighbors D S)
    (K : Finset (Fin D.B)) (hdis : Disjoint (selectedUsedOwners D S hz) K) :
    (∑ o∈selectedUsedOwners D S hz,ownerDeficit D o)≤
      ((D.B : ℝ)-(K.card : ℝ))*(gapCap : ℝ)-1+(∑ o∈K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o) := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (selectedUsedOwners D S hz∪K))
    (fun o _ _ => ownerDeficit_nonneg D o)
  have htotal : (∑ o : Fin D.B,ownerDeficit D o)=(D.B : ℝ)*(gapCap : ℝ)-1 := by
    simp only [ownerDeficit,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,(Energy.Analytic.RadialStrictVoronoiCover.arc_sum D)]
  have hk : (∑ o∈K,ownerDeficit D o)=(K.card : ℝ)*(gapCap : ℝ)-(∑ o∈K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o) := by
    simp only [ownerDeficit,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  rw [Finset.sum_union hdis,htotal,hk] at h
  linarith only [h]

/-- This equality is where multiplicities are removed. Patch mate arcs
remain in the face capacities; no physical owner is charged twice. -/
theorem selected_deficit_disjoint_zero_repeat (hz : ShellNeighbors D S)
    (hr : (selectedRepeatedOwners D S hz).card=0)
    (K : Finset (Fin D.B)) (hdis : Disjoint (selectedUsedOwners D S hz) K) :
    (∑ c : Charge D S,ownerDeficit D (chargeOwner D S hz c))≤
      ((D.B : ℝ)-(K.card : ℝ))*(gapCap : ℝ)-1+(∑ o∈K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o) := by
  rw [selected_deficit_exact,selectedRepeatDeficit_eq_zero D S hz hr,add_zero]
  exact used_deficit_disjoint_bound D S hz K hdis

theorem b15_unselected_short_cap_deficit (hB : D.B=15) (hz : ShellNeighbors D S)
    (hr : (selectedRepeatedOwners D S hz).card=0)
    {a : Fin D.B} (ha : a∈D.shortEarStarts)
    (hdis : Disjoint (selectedUsedOwners D S hz) (window a)) :
    (∑ c : Charge D S,ownerDeficit D (chargeOwner D S hz c))≤
      12*(gapCap : ℝ)-5/6 := by
  have hk : (window a).card=3 := by
    rw [←DiskCovering.N23.Lower.Classification.B15Caps.short_window_eq,D.ownerArcBlock_card hB a 3 (by omega)]
  have h := selected_deficit_disjoint_zero_repeat D S hz hr (window a) hdis
  have hs := D.short_ear_block_short hB ha
  have hB' : (D.B : ℝ)=15 := by exact_mod_cast hB
  have hk' : ((window a).card : ℝ)=3 := by exact_mod_cast hk
  rw [hB',hk'] at h
  linarith only [h,hs]

/-- The existing coarse pointwise bounds accept any valid bound on the
sum of actual charge deficits, including a cap saving. -/
theorem coarse_budget_of_deficit (hz : ShellNeighbors D S) {b : ℝ}
    (hb : (∑ c : Charge D S,ownerDeficit D (chargeOwner D S hz c))≤b) :
    1≤(Fintype.card (NormalFace D S) : ℝ)*(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3 : ℝ)+
      2*(Fintype.card (PatchFace D S) : ℝ)*(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3 : ℝ)+
      (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3 : ℝ)*b := by
  have h := coarse_priced_demand D S hz
  have hp := mul_le_mul_of_nonneg_left hb
    (by norm_num [DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3] :
      (0 : ℝ)≤(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3 : ℝ))
  simp only [coarseCost,Finset.sum_add_distrib,←Finset.mul_sum] at h
  have hconst : (∑ c : Charge D S,match c with
      | .inl _ => (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3 : ℝ)
      | .inr _ => (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3 : ℝ))=
      (Fintype.card (NormalFace D S) : ℝ)*(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3 : ℝ)+
      2*(Fintype.card (PatchFace D S) : ℝ)*(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3 : ℝ) := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  change 1≤(∑ c : Charge D S,match c with
      | .inl _ => (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3 : ℝ)
      | .inr _ => (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3 : ℝ))+
      (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3 : ℝ)*
        ∑ i : Charge D S,((gapCap : ℝ)-(Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz i)) at h
  rw [hconst] at h
  dsimp only [ownerDeficit] at hp
  linarith only [h,hp]

/-- B=15 already needs at least six selected charges if none repeat.
This statement does not require an outer cap or a full root star. -/
theorem b15_five_charge_zero_repeat_impossible (hB : D.B=15)
    (hz : ShellNeighbors D S) (hr : (selectedRepeatedOwners D S hz).card=0)
    (hc : Fintype.card (Charge D S)≤5) : False := by
  have h := grouped_coarse_budget D S hz
  rw [hB,selectedRepeatDeficit_eq_zero D S hz hr] at h
  have hc' : (Fintype.card (NormalFace D S) : ℝ)+
      2*(Fintype.card (PatchFace D S) : ℝ)≤5 := by
    exact_mod_cast (show Fintype.card (NormalFace D S)+
      2*Fintype.card (PatchFace D S)≤5 by rw [←charge_card D S];exact hc)
  have hp : (0 : ℝ)≤(Fintype.card (PatchFace D S) : ℝ) := Nat.cast_nonneg _
  norm_num only [DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3,DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3,
    DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3,gapCap,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] at h
  nlinarith only [h,hc',hp]

theorem b15_unselected_short_cap_six_charge_impossible (hB : D.B=15)
    (hz : ShellNeighbors D S) (hr : (selectedRepeatedOwners D S hz).card=0)
    (hc : Fintype.card (Charge D S)≤6)
    {a : Fin D.B} (ha : a∈D.shortEarStarts)
    (hdis : Disjoint (selectedUsedOwners D S hz) (window a)) : False := by
  have h := coarse_budget_of_deficit D S hz
    (b15_unselected_short_cap_deficit D S hB hz hr ha hdis)
  have hc' : (Fintype.card (NormalFace D S) : ℝ)+
      2*(Fintype.card (PatchFace D S) : ℝ)≤6 := by
    exact_mod_cast (show Fintype.card (NormalFace D S)+
      2*Fintype.card (PatchFace D S)≤6 by rw [←charge_card D S];exact hc)
  have hp : (0 : ℝ)≤(Fintype.card (PatchFace D S) : ℝ) := Nat.cast_nonneg _
  norm_num only [DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3,DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3,
    DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3,gapCap,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] at h
  nlinarith only [h,hc',hp]

/-- Paired patch ports retain their true mates and are first summed by
the existing two-incidence theorem. Only then is the charge deficit
bounded. This form does not assume global support-owner injectivity. -/
theorem no_pair_budget_of_deficit (hz : ShellNeighbors D S) {η c q δ b : ℝ}
    (hη : η∈Set.Icc (0 : ℝ) (3/10)) (hq : 0≤q) (hnop : noPatchPairs D S)
    (hpoint : ∀ f : Face D S, normal D S f →
      pricedEnvelope .E U η (portArc D S hz (f,0))+
        (∑ j∈patchEnds D S f,pricedEnvelope .J U η
          (max (portArc D S hz (f,0)) (portArc D S hz (mate D S (f,j))))/2)≤
      c+q*((gapCap : ℝ)-portArc D S hz (f,0))+
        (∑ j∈patchEnds D S f,(c+q*((gapCap : ℝ)-portArc D S hz (mate D S (f,j)))) )-
        ((patchEnds D S f).card : ℝ)*δ)
    (hb : (∑ x : Charge D S,ownerDeficit D (chargeOwner D S hz x))≤b) :
    1≤(Fintype.card (Charge D S) : ℝ)*c+q*b+2*η-
      2*(Fintype.card (PatchFace D S) : ℝ)*δ := by
  let value : Port D S→ℝ := fun p => pricedEnvelope .J U η (pairedArc D S hz p)/2
  let nv : Face D S→ℝ := fun f => pricedEnvelope .E U η (portArc D S hz (f,0))
  let line : ℝ→ℝ := fun a => c+q*((gapCap : ℝ)-a)
  have hsym (p : Port D S) : value (mate D S p)=value p := by
    dsimp only [value,pairedArc]
    rw [mate_involutive D S p,max_comm]
  have hgroup (f : Face D S) (hf : normal D S f) :
      nv f+(∑ j : Fin 2,if ¬normal D S (mate D S (f,j)).1 then value (f,j) else 0)≤
      line (portArc D S hz (f,0))+(∑ j : Fin 2,
        if ¬normal D S (mate D S (f,j)).1 then line (portArc D S hz (mate D S (f,j))) else 0)-
        ((patchEnds D S f).card : ℝ)*δ := by
    simpa only [patchEnds,Finset.sum_filter,Finset.sum_div,nv,line,value,pairedArc,
      normal_portArc_shared D S hz f hf] using hpoint f hf
  have hs := DiskCovering.N23.Lower.Geometry.EarNoPatchPairPrice.budget (mate D S) (mate_involutive D S)
    (normal D S) value nv (fun f => line (portArc D S hz (f,0)))
    (fun p => line (portArc D S hz p)) δ hsym hnop hgroup
  change (∑ f : Face D S,envelopeValue D S hz η f)≤_ at hs
  rw [port_cost_sum D S hz line] at hs
  have hp := mul_le_mul_of_nonneg_left hb hq
  have hc : (∑ x : Charge D S,line ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz x)))≤
      (Fintype.card (Charge D S) : ℝ)*c+q*b := by
    dsimp only [line]
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum]
    dsimp only [ownerDeficit] at hp
    linarith only [hp]
  have hd := envelope_demand D S hz hη
  linarith only [hs,hc,hd]

theorem zero_or_one_patch_budget_of_deficit (hz : ShellNeighbors D S)
    (hp : Fintype.card (PatchFace D S)≤1) {b : ℝ}
    (hb : (∑ c : Charge D S,ownerDeficit D (chargeOwner D S hz c))≤b) :
    1≤(Fintype.card (Charge D S) : ℝ)*(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.cost1 : ℝ)+
      (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price1 : ℝ)*b+2*(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.eta1 : ℝ)-
      2*(Fintype.card (PatchFace D S) : ℝ)*DiskCovering.N23.Lower.Geometry.EarSevenPrice.delta1 := by
  apply no_pair_budget_of_deficit D S hz
    (by norm_num [DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.eta1])
    (by norm_num [DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price1]) (noPatchPairs_of_card_le_one D S hp) ?_ hb
  intro f hf
  have h := DiskCovering.N23.Lower.Geometry.EarSevenPrice.normal_ends1 (portArc_mem D S hz (f,0))
    (fun j => portArc D S hz (mate D S (f,j))) (fun j => portArc_mem D S hz _)
    (patchEnds D S f) (patchEnds_card_le_one D S hp f)
  simpa only [DiskCovering.N23.Lower.Geometry.EarSevenPrice.E1,DiskCovering.N23.Lower.Geometry.EarSevenPrice.J1,
    DiskCovering.N23.Lower.Geometry.EarSevenPrice.line1,Finset.sum_div] using h

/-- The narrow but strict bound is 3124038037/3125000000. Both actual
ports of the one patch have been included before applying the cap saving. -/
theorem b15_unselected_short_cap_one_patch_seven_charge_impossible
    (hB : D.B=15) (hz : ShellNeighbors D S)
    (hr : (selectedRepeatedOwners D S hz).card=0)
    (hc : Fintype.card (Charge D S)≤7) (hp : Fintype.card (PatchFace D S)=1)
    {a : Fin D.B} (ha : a∈D.shortEarStarts)
    (hdis : Disjoint (selectedUsedOwners D S hz) (window a)) : False := by
  have h := zero_or_one_patch_budget_of_deficit D S hz (by omega :
      Fintype.card (PatchFace D S)≤1)
    (b15_unselected_short_cap_deficit D S hB hz hr ha hdis)
  have hc' : (Fintype.card (Charge D S) : ℝ)≤7 := by exact_mod_cast hc
  rw [hp] at h
  norm_num only [DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.cost1,DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price1,
    DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.eta1,DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.npCost1,
    DiskCovering.N23.Lower.Geometry.EarSevenPrice.delta1,gapCap,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] at h
  nlinarith only [h,hc']

/-- In B=15 a degree-six star has at most one patch. Thus every such
zero-repeat star must select at least one endpoint of each true short cap. -/
theorem b15_degree_six_unselected_short_cap_zero_repeat_impossible
    (hB : D.B=15) (hz : ShellNeighbors D S) (hd : D.rootDegree=6)
    (hr : (selectedRepeatedOwners D S hz).card=0)
    {a : Fin D.B} (ha : a∈D.shortEarStarts)
    (hdis : Disjoint (selectedUsedOwners D S hz) (window a)) : False := by
  have hcounts := D.fifteen_owner_central_counts hB
  have hface : Fintype.card (Face D S)=6 := by
    rw [←r1_rootDegree_eq_star D S hcounts.2.1]
    exact hd
  have hsplit := Fintype.card_congr (faceSplit D S)
  simp only [Fintype.card_sum] at hsplit
  have hports := charge_count D S hz
  rw [hcounts.1] at hports
  have he := charge_card D S
  have hp : Fintype.card (PatchFace D S)≤1 := by omega
  by_cases hp0 : Fintype.card (PatchFace D S)=0
  · exact b15_unselected_short_cap_six_charge_impossible D S hB hz hr (by omega) ha hdis
  · exact b15_unselected_short_cap_one_patch_seven_charge_impossible D S hB hz hr
      (by omega) (by omega) ha hdis

/-- A low-degree star disjoint from a short cap is reduced to two exact
actual face counts. No claim is made that either remaining count is false. -/
theorem b15_unselected_short_cap_low_degree_residual
    (hB : D.B=15) (hz : ShellNeighbors D S) (hd : D.rootDegree≤6)
    (hr : (selectedRepeatedOwners D S hz).card=0)
    {a : Fin D.B} (ha : a∈D.shortEarStarts)
    (hdis : Disjoint (selectedUsedOwners D S hz) (window a)) :
    (D.rootDegree=4 ∧ Fintype.card (NormalFace D S)=1 ∧ Fintype.card (PatchFace D S)=3) ∨
    (D.rootDegree=5 ∧ Fintype.card (NormalFace D S)=3 ∧ Fintype.card (PatchFace D S)=2) := by
  have hcounts := D.fifteen_owner_central_counts hB
  have hface := r1_rootDegree_eq_star D S hcounts.2.1
  have hsplit := Fintype.card_congr (faceSplit D S)
  simp only [Fintype.card_sum] at hsplit
  have hports := charge_count D S hz
  rw [hcounts.1] at hports
  have he := charge_card D S
  have hsmall : ¬Fintype.card (Charge D S)≤6 := fun hc =>
    b15_unselected_short_cap_six_charge_impossible D S hB hz hr hc ha hdis
  have hlow := normal_patch_four D S
  have hnot6 : D.rootDegree≠6 := fun hm =>
    b15_degree_six_unselected_short_cap_zero_repeat_impossible D S hB hz hm hr ha hdis
  omega

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar

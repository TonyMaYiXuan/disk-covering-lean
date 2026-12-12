module

public import DiskCovering.N23.Lower.Classification.ShortPatchPairCapacity
public import DiskCovering.N23.Lower.Classification.B15NonadjacentCapEar
public import DiskCovering.N23.Lower.Classification.SixChargePatchPartition
public import DiskCovering.N23.Lower.Classification.B15UnselectedCapBudget
public import DiskCovering.N23.Lower.Geometry.SixChargePairedShortPrice
public import DiskCovering.N23.Lower.Classification.B15UnselectedCapThreeFan

@[expose] public section

/-! Every original B15 origin star with no repeated selected owner
has all seven actual rim charges. The entire smaller-charge domain is
excluded by the actual short-patch/two-mate argument, with no cap
assumption. Full charge is a conclusion here, not a new input goal.
It recovers all original rim edges, positivity of all fans and the
local short geometry of every actual patch.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

/-- The only owner resource used by the price: six different selected
owners in the original fifteen-owner boundary. No unselected rim
owner is promoted to a seventh charge.
-/
theorem short_pair_arc_resource (hB : D.B=15) (hz : ShellNeighbors D S)
    (hn : Fintype.card (NormalFace D S)=2)
    (hp : Fintype.card (PatchFace D S)=2)
    (hr : (selectedRepeatedOwners D S hz).card=0)
    (f g : PatchFace D S) (hfg : f≠g) :
    1-9*(gapCap : ℝ)≤
      (∑ e : ShortPairECharge D S,shortPairArc D S hz g e)+
        (∑ j : Fin 2,portArc D S hz (f.val,j)) := by
  have hc : Fintype.card (Charge D S)=6 := by rw [charge_card D S,hn,hp]
  have hd := selected_deficit_disjoint_zero_repeat D S hz hr ∅ (by simp)
  simp only [ownerDeficit,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,hc,Finset.card_empty,Finset.sum_empty,nsmul_eq_mul,
    Nat.cast_ofNat,Nat.cast_zero,sub_zero,add_zero,hB] at hd
  rw [short_pair_arc_sum D S hz hp f g hfg]
  linarith only [hd]

/-- Original N=2, P=2, zero-selected-repeat stars cannot occur in
the fifteen-owner class. The genuine short patch and distinct mate
map are constructed internally from the original geometry.
-/
theorem two_normal_two_patch_short_pair_impossible (hB : D.B=15)
    (hz : ShellNeighbors D S) (hd : D.centralDeep.card=1)
    (hs : D.centralShell.card=7)
    (hn : Fintype.card (NormalFace D S)=2)
    (hp : Fintype.card (PatchFace D S)=2)
    (hr : (selectedRepeatedOwners D S hz).card=0) : False := by
  obtain ⟨g,hg⟩ := short_patch_exists_of_two_two D S hz hd hs hn hp
  have hother : ((Finset.univ : Finset (PatchFace D S)).erase g).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (Finset.mem_univ g),Finset.card_univ,hp]
    norm_num
  obtain ⟨f,hf⟩ := hother
  have hfg : f≠g := (Finset.mem_erase.mp hf).1
  have hcard : Fintype.card (ShortPairECharge D S)=4 := by
    simp only [ShortPairECharge,Fintype.card_sum,Fintype.card_fin,hn]
  have hsum := short_pair_arc_resource D S hB hz hn hp hr f g hfg
  have hbudget := DiskCovering.N23.Lower.Geometry.SixChargePairedShortPrice.envelope_strict
    hcard (shortPairMateIndex D S f) (shortPairMateIndex_injective D S hp f g hfg)
    (shortPairArc D S hz g) (fun j=>portArc D S hz (f.val,j))
    (shortPairArc_mem D S hz g) (fun j=>portArc_mem D S hz (f.val,j)) hsum
  have hdemand := short_pair_envelope_demand D S hz hp f g hfg hg
  exact (not_lt_of_ge hdemand) hbudget

/-- The previous count reduction and the new paired-short price
close all original at-most-six-charge zero-repeat B15 stars. The
physical cap count, root-neighbor positions and fan lengths are free.
-/
theorem b15_at_most_six_charge_zero_repeat_impossible
    (hB : D.B=15) (hz : ShellNeighbors D S)
    (hr : (selectedRepeatedOwners D S hz).card=0)
    (hc : Fintype.card (Charge D S)≤6) : False := by
  have hc' : Fintype.card (Charge D S)=6 := by
    have hlo : ¬Fintype.card (Charge D S)≤5 :=
      fun h => b15_five_charge_zero_repeat_impossible D S hB hz hr h
    omega
  have hp' : 2≤Fintype.card (PatchFace D S) := by
    by_contra h
    have hp : Fintype.card (PatchFace D S)≤1 := by omega
    have hb := selected_no_pair_budget_with_repeat D S hz
      (η:=(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.eta1 : ℝ))
      (c:=(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.cost1 : ℝ))
      (q:=(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price1 : ℝ))
      (δ:=DiskCovering.N23.Lower.Geometry.EarSevenPrice.delta1)
      (by norm_num [DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.eta1])
      (by norm_num [DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price1])
      (noPatchPairs_of_card_le_one D S hp) (by
        intro f _
        have hb := DiskCovering.N23.Lower.Geometry.EarSevenPrice.normal_ends1 (portArc_mem D S hz (f,0))
          (fun j=>portArc D S hz (mate D S (f,j))) (fun j=>portArc_mem D S hz _)
          (patchEnds D S f) (patchEnds_card_le_one D S hp f)
        simpa only [DiskCovering.N23.Lower.Geometry.EarSevenPrice.E1,DiskCovering.N23.Lower.Geometry.EarSevenPrice.J1,
          DiskCovering.N23.Lower.Geometry.EarSevenPrice.line1,Finset.sum_div] using hb)
    rw [hc',hB,selectedRepeatDeficit_eq_zero D S hz hr] at hb
    have hsplit := Fintype.card_congr (faceSplit D S)
    simp only [Fintype.card_sum] at hsplit
    have hpR : ((Fintype.card (Face D S)-Fintype.card (NormalFace D S) : ℕ) : ℝ)≤1 := by
      exact_mod_cast (show Fintype.card (Face D S)-Fintype.card (NormalFace D S)≤1 by omega)
    norm_num [DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.eta1,DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price1,
      DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.cost1,DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.npCost1,
      DiskCovering.N23.Lower.Geometry.EarSevenPrice.delta1,gapCap] at hb
    linarith only [hb,hpR]
  rw [charge_card D S] at hc'
  have hfaces := normal_patch_four D S
  have hn : Fintype.card (NormalFace D S)=2 := by omega
  have hp : Fintype.card (PatchFace D S)=2 := by omega
  have hcounts := D.fifteen_owner_central_counts hB
  exact two_normal_two_patch_short_pair_impossible D S hB hz
    hcounts.2.1 hcounts.1 hn hp hr

theorem b15_zero_repeat_charge_card
    (hB : D.B=15) (hz : ShellNeighbors D S)
    (hr : (selectedRepeatedOwners D S hz).card=0) :
    Fintype.card (Charge D S)=7 := by
  have hupper : Fintype.card (Charge D S)≤7 := by
    have hs := (D.fifteen_owner_central_counts hB).1
    simpa only [charge_card D S,hs] using charge_count D S hz
  have hnot : ¬Fintype.card (Charge D S)≤6 :=
    fun hc=>b15_at_most_six_charge_zero_repeat_impossible D S hB hz hr hc
  omega

/-- Full charge refers to the same original seven-vertex rim. -/
theorem b15_zero_repeat_full_charge
    (hB : D.B=15) (hz : ShellNeighbors D S)
    (hr : (selectedRepeatedOwners D S hz).card=0) :
    Fintype.card (Charge D S)=D.centralShell.card := by
  rw [b15_zero_repeat_charge_card D S hB hz hr,
    (D.fifteen_owner_central_counts hB).1]

theorem b15_zero_repeat_chargeEdge_bijective
    (hB : D.B=15) (hz : ShellNeighbors D S)
    (hr : (selectedRepeatedOwners D S hz).card=0) :
    Function.Bijective (chargeEdge D S hz) := by
  have hfull : Fintype.card (Charge D S)=D.centralBoundary.size :=
    (b15_zero_repeat_full_charge D S hB hz hr).trans D.centralBoundary_size.symm
  exact NormalOwnerGrouping.chargeEdge_bijective D S hz hfull

/-- Surjectivity to the original rim, followed by original charge-owner
injectivity, recovers injectivity of all rim supporters. No arbitrary
owner collision is discarded.
-/
theorem b15_zero_repeat_support_injective
    (hB : D.B=15) (hz : ShellNeighbors D S)
    (hr : (selectedRepeatedOwners D S hz).card=0) :
    Function.Injective D.supportOwner := by
  have he := b15_zero_repeat_chargeEdge_bijective D S hB hz hr
  have ho := zero_repeat_chargeOwner_injective D S hz hr
  intro i j hij
  obtain ⟨c,hc⟩ := he.2 i
  obtain ⟨d,hd⟩ := he.2 j
  have hc' : chargeOwner D S hz c=chargeOwner D S hz d := by
    change D.supportOwner (chargeEdge D S hz c)=D.supportOwner (chargeEdge D S hz d)
    rw [hc,hd]
    exact hij
  exact hc.symm.trans ((congrArg (chargeEdge D S hz) (ho hc')).trans hd)

theorem b15_zero_repeat_all_fans_positive
    (hB : D.B=15) (hz : ShellNeighbors D S)
    (hr : (selectedRepeatedOwners D S hz).card=0)
    (i : Fin D.centralBoundary.size) : 0<D.fanLength i := by
  have hfull : Fintype.card (Charge D S)=D.centralBoundary.size :=
    (b15_zero_repeat_full_charge D S hB hz hr).trans D.centralBoundary_size.symm
  exact full_charge_no_repeat_fans_positive D S hz hfull hr
    (D.fifteen_owner_central_counts hB).2.2 i

theorem b15_zero_repeat_all_patches_short
    (hB : D.B=15) (hz : ShellNeighbors D S)
    (hr : (selectedRepeatedOwners D S hz).card=0) (f : PatchFace D S) :
    ShortPatch D S hz f :=
  full_charge_short_patch D S hz (D.fifteen_owner_central_counts hB).2.1
    (b15_zero_repeat_full_charge D S hB hz hr) f

theorem b15_zero_repeat_degree_patch_identity
    (hB : D.B=15) (hz : ShellNeighbors D S)
    (hr : (selectedRepeatedOwners D S hz).card=0) :
    D.rootDegree+Fintype.card (PatchFace D S)=7 := by
  have hcharge := b15_zero_repeat_charge_card D S hB hz hr
  rw [charge_card D S] at hcharge
  have hsplit := Fintype.card_congr (faceSplit D S)
  simp only [Fintype.card_sum] at hsplit
  have hdegree := r1_rootDegree_eq_star D S (D.fifteen_owner_central_counts hB).2.1
  omega

/-- Four arithmetic alternatives for the actual face counts. They
are necessary count identities, not an enumeration of realizations
and not an exclusion of any of these full-charge alternatives.
-/
theorem b15_zero_repeat_face_counts
    (hB : D.B=15) (hz : ShellNeighbors D S)
    (hr : (selectedRepeatedOwners D S hz).card=0) :
    (D.rootDegree=4 ∧ Fintype.card (NormalFace D S)=1 ∧
      Fintype.card (PatchFace D S)=3) ∨
    (D.rootDegree=5 ∧ Fintype.card (NormalFace D S)=3 ∧
      Fintype.card (PatchFace D S)=2) ∨
    (D.rootDegree=6 ∧ Fintype.card (NormalFace D S)=5 ∧
      Fintype.card (PatchFace D S)=1) ∨
    (D.rootDegree=7 ∧ Fintype.card (NormalFace D S)=7 ∧
      Fintype.card (PatchFace D S)=0) := by
  have hc := b15_zero_repeat_charge_card D S hB hz hr
  rw [charge_card D S] at hc
  have hd := b15_zero_repeat_degree_patch_identity D S hB hz hr
  have hlow := normal_patch_four D S
  omega

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar

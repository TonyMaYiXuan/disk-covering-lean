module

public import DiskCovering.N23.Lower.Classification.R1SupportResidual

@[expose] public section

/-! Consume the unique physical repeated owner in actual incomplete R1
stars. The NP proof retains every original mate and max-paired arc;
only the exact owner-fiber deficit bookkeeping differs from the old
distinct-owner argument. The all-normal proof merges the real NN pair.
No new numerical point record or independent patch geometry is used.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

/-- Six charges and at most one true P are impossible, including the
single-repeated-owner case. Both P endpoints retain their original N
mates and max arguments in the joint NP price. -/
theorem r1_at_most_six_charge_at_most_one_patch_impossible
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hz : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (hc : Fintype.card (Charge D S)≤6)
    (hp : Fintype.card (PatchFace D S)≤1) : False := by
  let hsn:=single_deep_shell_neighbors D S hz
  have h := selected_no_pair_budget_with_repeat D S hsn
    (η:=(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.eta1 : ℝ))
    (c:=(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.cost1 : ℝ))
    (q:=(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price1 : ℝ))
    (δ:=DiskCovering.N23.Lower.Geometry.EarSevenPrice.delta1)
    (show (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.eta1 : ℝ)∈Set.Icc (0 : ℝ) (3/10) by
      norm_num [DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.eta1])
    (show (0 : ℝ)≤(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price1 : ℝ) by
      norm_num [DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price1])
    (noPatchPairs_of_card_le_one D S hp) (by
      intro f hf
      have h:=DiskCovering.N23.Lower.Geometry.EarSevenPrice.normal_ends1 (portArc_mem D S hsn (f,0))
        (fun j=>portArc D S hsn (mate D S (f,j))) (fun j=>portArc_mem D S hsn _)
        (patchEnds D S f) (patchEnds_card_le_one D S hp f)
      simpa only [DiskCovering.N23.Lower.Geometry.EarSevenPrice.E1,DiskCovering.N23.Lower.Geometry.EarSevenPrice.J1,
        DiskCovering.N23.Lower.Geometry.EarSevenPrice.line1,Finset.sum_div] using h)
  have hd:=b14_selected_repeat_deficit_le_gap D S hB hs hq hsn
  have hcR : (Fintype.card (Charge D S) : ℝ)≤6 := by exact_mod_cast hc
  have hpR : (Fintype.card (PatchFace D S) : ℝ)≤1 := by exact_mod_cast hp
  rw [hB] at h
  norm_num [-Fintype.card_subtype_compl,DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.eta1,
    DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price1,
    DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.cost1,DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.npCost1,
    DiskCovering.N23.Lower.Geometry.EarSevenPrice.delta1,gapCap] at h hd hcR
  nlinarith only [h,hd,hcR,hpR]

/-- An all-normal star with at most seven charges is also impossible.
When one owner repeats, its two actual adjacent N faces are merged at
that same owner and retain both original phases. -/
theorem r1_incomplete_no_patch_impossible
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hz : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (hc : Fintype.card (Charge D S)≤7)
    (hp : Fintype.card (PatchFace D S)=0) : False := by
  have hrle:=D.b14_repeated_support_count_le_one hB hs hq
  have hr : D.centralAngularCycle.repeatedOwners.card=1 := by
    by_contra hn
    have hzero : D.centralAngularCycle.repeatedOwners.card=0 := by omega
    have hfull:=r1_full_charge_of_original_repeat_zero D S hB hs hz hq hzero
    omega
  let hsn:=single_deep_shell_neighbors D S hz
  let G : NormalOwnerGrouping.Data D S :=
    { shell_neighbors:=hsn
      no_patch:=hp
      collision:=normalPair_of_collision_b14 D S hsn hB hq }
  have hrep : G.repeatCount=1:=r1_selected_repeat_one_of_original_repeat_one D S hB hs hz hq hr
  have hpairs : Fintype.card G.PairOwner=1:=G.pair_type_count.trans hrep
  have hnormal : G.normalCount=Fintype.card (Charge D S) := by
    change Fintype.card (NormalFace D S)=Fintype.card (Charge D S)
    rw [charge_card D S,hp]
    omega
  have hsingle:=G.single_pair_count
  have hused:=G.used_count
  rw [hpairs,hnormal] at hsingle
  rw [hrep,hnormal] at hused
  have hs5 : (Fintype.card G.SingleOwner : ℝ)≤5 := by
    exact_mod_cast (show Fintype.card G.SingleOwner≤5 by omega)
  have hu : G.usedOwners.card=Fintype.card G.SingleOwner+1 := by omega
  have hlow:=G.owner_net_lower
  have hupper:=Finset.sum_le_sum (fun o ho=>G.owner_net_price o ho)
  rw [Finset.sum_sub_distrib,G.ownerCost_sum] at hupper
  have harc:=NormalOwnerGrouping.disjoint_arc_lower D G.usedOwners ∅ (by simp)
  simp only [Finset.card_empty,Finset.sum_empty,Nat.cast_zero,sub_zero] at harc
  have hbudget : 1≤G.baseCost-1+
      ((D.B : ℝ)-(G.usedOwners.card : ℝ))*(gapCap : ℝ)+
      2*(DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceInput.eta : ℝ) := by
    linarith only [hlow,hupper,harc]
  simp only [hB,hu] at hbudget
  simp only [NormalOwnerGrouping.Data.baseCost,hpairs,Nat.cast_add,Nat.cast_one,
    one_mul] at hbudget
  norm_num [DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceInput.CE,DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceInput.CH,
    DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceInput.eta,gapCap] at hbudget
  change ((Fintype.card ↥G.singleOwners) : ℝ)≤5 at hs5
  rw [Fintype.card_coe] at hs5
  nlinarith only [hbudget,hs5]

/-- Every incomplete actual R1 star has one of these four face-count
rows. The six-charge (m=5,N=4,P=1) row and all-normal rows have been
excluded by actual paired capacities above, rather than omitted from
the arithmetic alternatives. -/
theorem r1_incomplete_charge_face_counts
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hz : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (hc : Fintype.card (Charge D S)≤7) :
    (Fintype.card (Charge D S)=6 ∧ D.rootDegree=4 ∧
      Fintype.card (NormalFace D S)=2 ∧ Fintype.card (PatchFace D S)=2) ∨
    (Fintype.card (Charge D S)=7 ∧ D.rootDegree=4 ∧
      Fintype.card (NormalFace D S)=1 ∧ Fintype.card (PatchFace D S)=3) ∨
    (Fintype.card (Charge D S)=7 ∧ D.rootDegree=5 ∧
      Fintype.card (NormalFace D S)=3 ∧ Fintype.card (PatchFace D S)=2) ∨
    (Fintype.card (Charge D S)=7 ∧ D.rootDegree=6 ∧
      Fintype.card (NormalFace D S)=5 ∧ Fintype.card (PatchFace D S)=1) := by
  have hlo:=r1_charge_count_ge_six D S hB hs hz hq
  have hports:=charge_card D S
  have hsplit:=Fintype.card_congr (faceSplit D S)
  simp only [Fintype.card_sum] at hsplit
  have hdegree:=r1_rootDegree_eq_star D S hz
  have hmin:=normal_patch_four D S
  have hP0 : Fintype.card (PatchFace D S)≠0:=
    fun hp=>r1_incomplete_no_patch_impossible D S hB hs hz hq hc hp
  have hC6P1 : ¬(Fintype.card (Charge D S)≤6 ∧ Fintype.card (PatchFace D S)≤1) :=
    fun h=>r1_at_most_six_charge_at_most_one_patch_impossible D S hB hs hz hq h.1 h.2
  omega

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar

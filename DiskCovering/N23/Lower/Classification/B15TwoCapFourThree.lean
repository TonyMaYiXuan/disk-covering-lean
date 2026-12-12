module

public import DiskCovering.N23.Lower.Classification.B15TwoCapShortSupport
public import DiskCovering.N23.Lower.Classification.B15FourThreeFans
public import DiskCovering.N23.Lower.Classification.B15FourFansCaps
public import DiskCovering.N23.Lower.Classification.NormalCapBudget

@[expose] public section

/-! The remaining 2+1+1 placement of four three-face fans is included in
this argument. No placement enumeration is used. Four three-face fans
and two real caps leave one one-face fan and two zero fans. The two zero
fans give exactly two repeated physical supporters. On the actual full
seven-wheel these are two NN packets and three ordinary N packets.

At least one original short cap has at most one selected supporter. Its
three actual responsibility arcs have total below one sixth of a turn,
so the already proved fixed N/NN prices yield a strict contradiction.
The main theorem retains the actual root-degree-seven hypothesis; it
does not assert that four large fans force that degree.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N23.Lower.Classification.B15ShortEars
open DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar OriginEarStar.NormalOwnerGrouping
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem b15_two_cap_seven_wheel_two_repeat_unique_one_impossible
    (hB : D.B=15) (hc : D.capCount=2) (hd : D.rootDegree=7)
    (hr : D.centralAngularCycle.repeatedOwners.card=2)
    (hone : ∀ i j : Fin D.centralBoundary.size,D.fanLength i=1 → D.fanLength j=1 → i=j) :
    False := by
  let S:=D.chosenOriginStar
  let G:=b15TwoCapNormalGrouping D S hB hc hd
  let hq:=(D.fifteen_owner_central_counts hB).2.2
  have hselected : ∀ o∈G.usedOwners,∃ i,D.supportOwner i=o := by
    intro o ho
    obtain ⟨c,_,hc⟩:=Finset.mem_image.mp ho
    exact ⟨chargeEdge D S G.shell_neighbors c,hc⟩
  obtain ⟨a,ha,hinter⟩:=D.b15_two_cap_short_ear_selected_le_one hB hc hq hone
    G.usedOwners hselected
  have hcard : (window a).card=3 := by
    rw [←DiskCovering.N23.Lower.Classification.B15Caps.short_window_eq,D.ownerArcBlock_card hB a 3 (by omega)]
  have harc := D.short_ear_block_short hB ha
  have hcounts:=b15TwoCapNormalGrouping_two_counts D S hB hc hd hr
  have hs : Fintype.card G.SingleOwner=3:=hcounts.1
  have hp : Fintype.card G.PairOwner=2:=hcounts.2.1
  have hu : G.usedOwners.card=5:=hcounts.2.2
  rcases G.cap_budget_cases (window a) hcard hinter harc.le with h | h | h
  all_goals
    dsimp only [OriginEarStar.NormalOwnerGrouping.Data.emptyCapBudget,OriginEarStar.NormalOwnerGrouping.Data.singleCapBudget,
      OriginEarStar.NormalOwnerGrouping.Data.pairCapBudget,OriginEarStar.NormalOwnerGrouping.Data.baseCost] at h
    simp only [hB,hs,hp,hu] at h
    norm_num [DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceInput.CE,DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceInput.CH,
      DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceInput.eta,gapCap] at h

/-- Conversely to the general zero-to-repeat injection, each actual NN
packet has its own middle zero fan. The packet owner fixes that support,
so two packets cannot give the same zero fan. -/
theorem b15_two_cap_seven_wheel_two_repeat_zero_count
    (hB : D.B=15) (hc : D.capCount=2) (hd : D.rootDegree=7)
    (hr : D.centralAngularCycle.repeatedOwners.card=2) : D.zeroFans.card=2 := by
  let S:=D.chosenOriginStar
  let G:=b15TwoCapNormalGrouping D S hB hc hd
  let hq:=(D.fifteen_owner_central_counts hB).2.2
  let f : G.PairOwner → {i // i∈D.zeroFans}:=
    fun o=>⟨(G.pair o).nextIndex,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(G.pair o).zero_middle hq⟩⟩
  have hinj : Function.Injective f := by
    intro o p he
    apply Subtype.ext
    have hi : (G.pair o).nextIndex=(G.pair p).nextIndex:=congrArg Subtype.val he
    have hs:=congrArg D.supportOwner hi
    rw [(G.pair o).support_next,(G.pair p).support_next,G.pair_owner,G.pair_owner] at hs
    exact hs
  have hlo:=Fintype.card_le_of_injective f hinj
  have hp : Fintype.card G.PairOwner=2:=
    (b15TwoCapNormalGrouping_two_counts D S hB hc hd hr).2.1
  simp only [Fintype.card_coe,hp] at hlo
  exact le_antisymm (D.zero_fan_count_le_two hq) hlo

/-- Seven true fan positions have total thirteen, with at most one
four-face fan. Two zero fans then leave at most one one-face fan. This
is a summed scalar inequality, with no finite fan-pattern search. -/
theorem b15_two_cap_two_zero_one_fan_count (hB : D.B=15) (hc : D.capCount=2)
    (hz : D.zeroFans.card=2) :
    ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
      (fun i=>D.fanLength i=1)).card≤1 := by
  let hq:=(D.fifteen_owner_central_counts hB).2.2
  have hsize : D.centralBoundary.size=7:=
    D.centralBoundary_size.trans (D.fifteen_owner_central_counts hB).1
  have hsum : (∑ i : Fin D.centralBoundary.size,D.fanLength i)=13 := by
    have h:=D.fanLength_sum_add_caps hq
    rw [hB,hc] at h
    omega
  have hpoint (i : Fin D.centralBoundary.size) :
      D.fanLength i+(if D.fanLength i=0 then 3 else 0)+
        (if D.fanLength i=1 then 2 else 0)≤3+(if D.fanLength i=4 then 1 else 0) := by
    have hb:=D.fanLength_bound hq i
    rw [hB] at hb
    split_ifs <;> omega
  have hs:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hpoint i)
  have hleft : (∑ i : Fin D.centralBoundary.size,
      (D.fanLength i+(if D.fanLength i=0 then 3 else 0)+(if D.fanLength i=1 then 2 else 0)))=
      13+3*D.zeroFans.card+2*((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
        (fun i=>D.fanLength i=1)).card := by
    simp [Finset.sum_add_distrib,Finset.sum_ite,hsum,zeroFans,Nat.mul_comm]
  have hright : (∑ i : Fin D.centralBoundary.size,(3+(if D.fanLength i=4 then 1 else 0)))=
      21+((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
        (fun i=>D.fanLength i=4)).card := by
    simp [Finset.sum_add_distrib,hsize,Nat.mul_comm]
  rw [hleft,hright,hz] at hs
  have hfour:=D.b15_at_most_one_four_fan_any_cap hB hq
  omega

/-- The complete two-cap/full-seven-wheel/two-repeat branch is closed.
The four-three-fan arrangement is only one consequence of this result. -/
theorem b15_two_cap_seven_wheel_two_repeat_impossible
    (hB : D.B=15) (hc : D.capCount=2) (hd : D.rootDegree=7)
    (hr : D.centralAngularCycle.repeatedOwners.card=2) : False := by
  have hz:=D.b15_two_cap_seven_wheel_two_repeat_zero_count hB hc hd hr
  have hone:=D.b15_two_cap_two_zero_one_fan_count hB hc hz
  apply D.b15_two_cap_seven_wheel_two_repeat_unique_one_impossible hB hc hd hr
  intro i j hi hj
  exact Finset.card_le_one.mp hone i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
    j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)

namespace FourThreeFrame
variable {D} (F : FourThreeFrame D)

theorem rest_card : F.rest.card=3 := by
  rw [rest,Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ,Fintype.card_fin,F.selected_card]
  have h := F.rim_size
  omega

theorem zeroFans_eq_rest_erase : D.zeroFans=F.rest.erase F.oneIndex := by
  ext i
  constructor
  · intro hi
    have hz:=(Finset.mem_filter.mp hi).2
    have hnot : i∉F.selected := by
      intro hs
      have h:=F.selected_length i hs
      omega
    have hne : i≠F.oneIndex := by
      intro he
      rw [he,F.one_length] at hz
      omega
    exact Finset.mem_erase.mpr ⟨hne,(F.mem_rest i).mpr hnot⟩
  · intro hi
    obtain ⟨hne,hr⟩:=Finset.mem_erase.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,F.rest_zero ((F.mem_rest i).mp hr) hne⟩

include F in
theorem zero_fan_count : D.zeroFans.card=2 := by
  rw [F.zeroFans_eq_rest_erase,Finset.card_erase_of_mem
    ((F.mem_rest F.oneIndex).mpr F.one_not_selected),F.rest_card]

include F in
theorem repeated_count : D.centralAngularCycle.repeatedOwners.card=2 := by
  let f : {i // i∈D.zeroFans} → {j // j∈D.centralAngularCycle.repeatedOwners} :=
    fun i=>⟨D.centralSupportSlot i.val,
      D.zero_support_repeated F.outside i.val (Finset.mem_filter.mp i.property).2⟩
  have hinj : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    exact D.zero_support_injective F.outside (Finset.mem_filter.mp i.property).2
      (Finset.mem_filter.mp j.property).2 (congrArg Subtype.val he)
  have hlo:=Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_coe,F.zero_fan_count] at hlo
  exact le_antisymm D.centralAngularCycle.actual_repeated_count_le_two hlo

include F in
theorem one_fan_unique (i j : Fin D.centralBoundary.size)
    (hi : D.fanLength i=1) (hj : D.fanLength j=1) : i=j := by
  have one (k : Fin D.centralBoundary.size) (hk : D.fanLength k=1) : k=F.oneIndex := by
    have hn : k∉F.selected := by
      intro hs
      have h:=F.selected_length k hs
      omega
    exact F.rest_nonzero_eq_one hn (by omega)
  exact (one i hi).trans (one j hj).symm

include F in
/-- All placements of the four actual three-face fans, including
2+1+1, are excluded when the original unique deep site has degree seven. -/
theorem full_wheel_false (hd : D.rootDegree=7) : False :=
  D.b15_two_cap_seven_wheel_two_repeat_unique_one_impossible
    F.boundary F.caps hd F.repeated_count F.one_fan_unique

end FourThreeFrame

theorem b15_two_cap_four_three_full_wheel_impossible
    (hB : D.B=15) (hc : D.capCount=2) (hd : D.rootDegree=7)
    (T : Finset (Fin D.centralBoundary.size)) (hT : T.card=4)
    (hthree : ∀ i∈T,D.fanLength i=3) : False :=
  (FourThreeFrame.full_wheel_false
    (F:={boundary:=hB,caps:=hc,selected:=T,selected_card:=hT,selected_length:=hthree}) hd)

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover

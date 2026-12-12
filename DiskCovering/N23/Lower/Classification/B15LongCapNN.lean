module

public import DiskCovering.N23.Lower.Classification.B15PositiveCapsNN
public import DiskCovering.N23.Lower.Classification.B15CapEndpointGeometry
public import DiskCovering.N23.Lower.Classification.NormalExceptionalBudget

@[expose] public section

/-! The entire original full-seven-wheel branch with a genuine long
outer cap is excluded. Two repeated supporters were excluded earlier.
One repeated supporter is handled by the original four-owner arc budget
and at most two exceptional selected endpoints. With no repetition,
two selected endpoints use their joint angle bound plus all four arcs.
Every original owner and every original phase is paid exactly once.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N23.Lower.Classification.B15ShortEars
open DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar OriginEarStar.NormalOwnerGrouping
open DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceInput
open scoped BigOperators Classical
noncomputable section

namespace B15LongCapBudget

/-- Linear comparison, not enumeration of endpoint types. The excess
coefficient of h over n is exactly 1/375 and both increments are positive. -/
theorem one_repeat_bound {n h : ℝ} (hs : n+h≤2) (hh : h≤1) :
    (5-n)*(CE : ℝ)+(1-h)*(CH : ℝ)+n*(21/200)+h*(137/1000)-1+
      (5+n+h)*(gapCap : ℝ)+(1/6)+2*(eta : ℝ)<1 := by
  norm_num [CE,CH,eta,gapCap]
  nlinarith only [hs,hh]

theorem zero_repeat_small_bound {n : ℝ} (hn : n≤1) :
    (7-n)*(CE : ℝ)+n*(21/200)-1+
      (4+n)*(gapCap : ℝ)+(1/6)+2*(eta : ℝ)<1 := by
  norm_num [CE,eta,gapCap]
  nlinarith only [hn]

theorem zero_repeat_joint_bound :
    5*(CE : ℝ)-1+6*(gapCap : ℝ)+(1/3)+2*(eta : ℝ)<1 := by
  norm_num [CE,eta,gapCap]

end B15LongCapBudget

namespace OriginEarStar
variable (D : StrictVoronoiCover) (S : OriginStar D)

theorem b15_seven_wheel_group_repeatCount (G : NormalOwnerGrouping.Data D S)
    (hB : D.B=15) (hd : D.rootDegree=7) :
    G.repeatCount=D.centralAngularCycle.repeatedOwners.card := by
  apply NormalOwnerGrouping.complete_repeated_card D S G.shell_neighbors
  have hcard:=b15_seven_wheel_normal_count D S hB hd
  rw [charge_card D S,hcard.1,hcard.2,D.centralBoundary_size,
    (D.fifteen_owner_central_counts hB).1]

theorem b15_seven_wheel_group_zero_counts (G : NormalOwnerGrouping.Data D S)
    (hB : D.B=15) (hd : D.rootDegree=7)
    (hr : D.centralAngularCycle.repeatedOwners.card=0) :
    Fintype.card G.SingleOwner=7 ∧ Fintype.card G.PairOwner=0 ∧ G.usedOwners.card=7 := by
  have hn : G.normalCount=7:=(b15_seven_wheel_normal_count D S hB hd).1
  have hrepeat : G.repeatCount=0:=(b15_seven_wheel_group_repeatCount D S G hB hd).trans hr
  have hp:=G.pair_type_count
  have hs:=G.single_pair_count
  have hu:=G.used_count
  omega

theorem b15_seven_wheel_group_one_counts (G : NormalOwnerGrouping.Data D S)
    (hB : D.B=15) (hd : D.rootDegree=7)
    (hr : D.centralAngularCycle.repeatedOwners.card=1) :
    Fintype.card G.SingleOwner=5 ∧ Fintype.card G.PairOwner=1 ∧ G.usedOwners.card=6 := by
  have hn : G.normalCount=7:=(b15_seven_wheel_normal_count D S hB hd).1
  have hrepeat : G.repeatCount=1:=(b15_seven_wheel_group_repeatCount D S G hB hd).trans hr
  have hp:=G.pair_type_count
  have hs:=G.single_pair_count
  have hu:=G.used_count
  omega

end OriginEarStar

namespace LongCap
variable {D : StrictVoronoiCover} {a : Fin D.B}

def longOwners (_P : D.LongCap a) : Finset (Fin D.B):=DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a 4

variable (P : D.LongCap a)

theorem longOwners_card (hB : D.B=15) : P.longOwners.card=4 :=
  D.ownerArcBlock_card hB a 4 (by omega)

theorem longOwners_arc (hB : D.B=15) : (∑ o∈P.longOwners,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)<1/6 := by
  apply D.b15_owner_block_short hB a 4 (Or.inr rfl)
  exact (D.mem_longChordStarts a).mp (D.long_shape_chord hB P.outer (P.face_indices 1))

include P in
theorem two_or_three_caps (hB : D.B=15) : D.capCount=2 ∨ D.capCount=3 := by
  have hsub : ({P.ear,P.outer} : Finset D.Face)⊆D.outerFaces := by
    intro f hf
    simp only [Finset.mem_insert,Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact P.face_outer 0
    · exact P.face_outer 1
  have hlo:=Finset.card_le_card hsub
  rw [Finset.card_pair (P.ear_ne_outer hB)] at hlo
  change 2≤D.capCount at hlo
  have hhi:=D.b15_capCount_le_three hB
  omega

include P in
theorem middles_missed (hB : D.B=15) (hq : D.outsideCentral.card=0) :
    advance a 1∈D.missedFanOwners hq ∧ advance a 2∈D.missedFanOwners hq := by
  rcases P.two_or_three_caps hB with hc | hc
  · rw [P.two_cap_missed_owners_eq hB hc hq]
    simp
  · exact P.three_cap_middles_missed hB hc hq

theorem selected_inter_subset_endpoints (hB : D.B=15) (hq : D.outsideCentral.card=0)
    (T : Finset (Fin D.B)) (hT : ∀ o∈T,∃ i,D.supportOwner i=o) :
    T∩P.longOwners⊆{a,advance a 3} := by
  have hm:=P.middles_missed hB hq
  have hn (j : Fin D.B) (hj : j∈D.missedFanOwners hq) : j∉T := by
    intro ht
    obtain ⟨i,hi⟩:=hT j ht
    exact (Finset.mem_sdiff.mp hj).2 (hi ▸ D.support_mem_fanOwnerUnion hq i)
  intro o ho
  obtain ⟨hot,hok⟩:=Finset.mem_inter.mp ho
  obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hok
  fin_cases k
  · simpa only [advance,Function.iterate_zero_apply] using
      (Finset.mem_insert_self a {advance a 3})
  · exact (hn _ hm.1 hot).elim
  · exact (hn _ hm.2 hot).elim
  · simp

theorem selected_inter_card_le_two (hB : D.B=15) (hq : D.outsideCentral.card=0)
    (T : Finset (Fin D.B)) (hT : ∀ o∈T,∃ i,D.supportOwner i=o) :
    (T∩P.longOwners).card≤2 := by
  have h:=(Finset.card_le_card (P.selected_inter_subset_endpoints hB hq T hT))
  have hn:=DiskCovering.N23.Lower.Classification.B15Caps.three_step_nontrivial_check
    ⟨D.B,by have h:=D.boundary_le_fifteen;omega⟩ hB a
  rwa [Finset.card_pair hn] at h

end LongCap

namespace OriginEarStar
variable (D : StrictVoronoiCover) (S : OriginStar D)
variable (G : NormalOwnerGrouping.Data D S)

include G in
theorem b15_long_cap_one_repeat_false (hB : D.B=15) (hd : D.rootDegree=7)
    {a : Fin D.B} (P : D.LongCap a)
    (hr : D.centralAngularCycle.repeatedOwners.card=1) : False := by
  let hq:=(D.fifteen_owner_central_counts hB).2.2
  have hselected : ∀ o∈G.usedOwners,∃ i,D.supportOwner i=o := by
    intro o ho
    obtain ⟨c,_,hc⟩:=Finset.mem_image.mp ho
    exact ⟨chargeEdge D S G.shell_neighbors c,hc⟩
  have hj : (G.exceptionalOwners P.longOwners).card≤2:=
    P.selected_inter_card_le_two hB hq G.usedOwners hselected
  have hcount:=G.exceptional_count P.longOwners
  have hsum : (G.exceptionalSingles P.longOwners).card+
      (G.exceptionalPairs P.longOwners).card≤2 := by omega
  have hrepeat : G.repeatCount=1:=(b15_seven_wheel_group_repeatCount D S G hB hd).trans hr
  have hpair : (G.exceptionalPairs P.longOwners).card≤1 := by
    have h:=G.exceptional_pairs_le P.longOwners
    rwa [hrepeat] at h
  have hsumR : ((G.exceptionalSingles P.longOwners).card : ℝ)+
      ((G.exceptionalPairs P.longOwners).card : ℝ)≤2 := by exact_mod_cast hsum
  have hpairR : ((G.exceptionalPairs P.longOwners).card : ℝ)≤1 := by exact_mod_cast hpair
  have hprice:=DiskCovering.N23.Lower.Classification.StrictVoronoiCover.B15LongCapBudget.one_repeat_bound hsumR hpairR
  obtain ⟨hs,hp,hu⟩:=b15_seven_wheel_group_one_counts D S G hB hd hr
  have hbudget:=G.exceptional_zero_budget P.longOwners (P.longOwners_arc hB).le
  simp only [hB,hs,hp,hu,P.longOwners_card hB] at hbudget
  norm_num only [Nat.cast_ofNat] at hbudget
  nlinarith only [hbudget,hprice]

include G in
theorem b15_long_cap_zero_repeat_false (hB : D.B=15) (hd : D.rootDegree=7)
    {a : Fin D.B} (P : D.LongCap a)
    (hr : D.centralAngularCycle.repeatedOwners.card=0) : False := by
  let hq:=(D.fifteen_owner_central_counts hB).2.2
  have hselected : ∀ o∈G.usedOwners,∃ i,D.supportOwner i=o := by
    intro o ho
    obtain ⟨c,_,hc⟩:=Finset.mem_image.mp ho
    exact ⟨chargeEdge D S G.shell_neighbors c,hc⟩
  have hj : (G.exceptionalOwners P.longOwners).card≤2:=
    P.selected_inter_card_le_two hB hq G.usedOwners hselected
  have hrepeat : G.repeatCount=0:=(b15_seven_wheel_group_repeatCount D S G hB hd).trans hr
  have hpair : (G.exceptionalPairs P.longOwners).card=0 := by
    have h:=G.exceptional_pairs_le P.longOwners
    rw [hrepeat] at h
    omega
  obtain ⟨hs,hp,hu⟩:=b15_seven_wheel_group_zero_counts D S G hB hd hr
  by_cases hsmall : (G.exceptionalOwners P.longOwners).card≤1
  · have hn : (G.exceptionalSingles P.longOwners).card≤1 := by
      have h:=G.exceptional_count P.longOwners
      rw [hpair] at h
      omega
    have hnR : ((G.exceptionalSingles P.longOwners).card : ℝ)≤1 := by exact_mod_cast hn
    have hprice:=DiskCovering.N23.Lower.Classification.StrictVoronoiCover.B15LongCapBudget.zero_repeat_small_bound hnR
    have hbudget:=G.exceptional_zero_budget P.longOwners (P.longOwners_arc hB).le
    simp only [hB,hs,hp,hu,P.longOwners_card hB,hpair] at hbudget
    norm_num at hbudget
    nlinarith only [hbudget,hprice]
  · have hcard : (G.exceptionalOwners P.longOwners).card=2 := by omega
    have hab : a≠advance a 3:=DiskCovering.N23.Lower.Classification.B15Caps.three_step_nontrivial_check
      ⟨D.B,by have h:=D.boundary_le_fifteen;omega⟩ hB a
    have hJ : G.exceptionalOwners P.longOwners={a,advance a 3} := by
      apply Finset.eq_of_subset_of_card_le
        (P.selected_inter_subset_endpoints hB hq G.usedOwners hselected)
      change ({a,advance a 3} : Finset (Fin D.B)).card ≤ (G.exceptionalOwners P.longOwners).card
      rw [Finset.card_pair hab,hcard]
    have ha : a∈G.usedOwners :=
      (Finset.mem_inter.mp (show a∈G.exceptionalOwners P.longOwners by rw [hJ];simp)).1
    have hb : advance a 3∈G.usedOwners :=
      (Finset.mem_inter.mp (show advance a 3∈G.exceptionalOwners P.longOwners by rw [hJ];simp)).1
    have hempty : G.repeatedOwners=∅:=Finset.card_eq_zero.mp hrepeat
    have hnot (o : Fin D.B) : o∉G.repeatedOwners := by rw [hempty];simp
    let p : G.SingleOwner:=⟨a,Finset.mem_sdiff.mpr ⟨ha,hnot a⟩⟩
    let q : G.SingleOwner:=⟨advance a 3,Finset.mem_sdiff.mpr ⟨hb,hnot _⟩⟩
    have hf : D.supportOwner (normalIndex D S (G.single p).val (G.single p).property)=a :=
      G.single_owner p
    have hg : D.supportOwner (normalIndex D S (G.single q).val (G.single q).property)=advance a 3 :=
      G.single_owner q
    have hphysical:=two_normal_long_cap_net D S hB P (G.single p) (G.single q) hf hg
    have hnetp : G.ownerNet (eta : ℝ) a=G.singleNet (eta : ℝ) p:=G.ownerNet_single _ p
    have hnetq : G.ownerNet (eta : ℝ) (advance a 3)=G.singleNet (eta : ℝ) q:=G.ownerNet_single _ q
    have hjoint : (∑ o∈G.exceptionalOwners P.longOwners,G.ownerNet (eta : ℝ) o)+
        (∑ o∈P.longOwners,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)<1/3 := by
      rw [hJ,Finset.sum_pair hab,hnetp,hnetq]
      dsimp only [NormalOwnerGrouping.Data.singleNet,DiskCovering.N23.Lower.Classification.StrictVoronoiCover.LongCap.longOwners]
      norm_num only [eta,Rat.cast_div,Rat.cast_ofNat]
      nlinarith only [hphysical]
    have hn : (G.exceptionalSingles P.longOwners).card=2 := by
      have h:=G.exceptional_count P.longOwners
      rw [hcard,hpair] at h
      omega
    have hcost : (∑ o∈G.exceptionalOwners P.longOwners,G.ownerCost o)=2*(CE : ℝ) := by
      rw [G.exceptional_cost_sum,hn,hpair]
      norm_num
    have hbudget:=G.exceptional_joint_budget P.longOwners hjoint
    dsimp only [NormalOwnerGrouping.Data.baseCost] at hbudget
    simp only [hB,hs,hp,hu,P.longOwners_card hB,hcard,hcost] at hbudget
    norm_num only [Nat.cast_ofNat,zero_mul,add_zero] at hbudget
    have hprice:=DiskCovering.N23.Lower.Classification.StrictVoronoiCover.B15LongCapBudget.zero_repeat_joint_bound
    nlinarith only [hbudget,hprice]

end OriginEarStar

namespace LongCap
variable {D : StrictVoronoiCover} {a : Fin D.B} (P : D.LongCap a)

include P in
/-- Every original full seven-wheel with a real long cap is excluded.
The two cap counts and the three possible original repetition counts
are derived from the actual diagram, not supplied by a model catalogue. -/
theorem full_seven_wheel_false (hB : D.B=15) (hd : D.rootDegree=7) : False := by
  have hc : 0<D.capCount := by
    rcases P.two_or_three_caps hB with hc | hc <;> omega
  have hrepeat:=D.b15_positive_caps_seven_wheel_repeated_le_one hB hc hd
  let S:=D.chosenOriginStar
  let hq:=(D.fifteen_owner_central_counts hB).2.2
  let G:=b15NormalGroupingOfFanPosition D S hB hd hq (D.b15_fanPosition_injective hB hq)
  by_cases hr : D.centralAngularCycle.repeatedOwners.card=0
  · exact b15_long_cap_zero_repeat_false D S G hB hd P hr
  · have hr1 : D.centralAngularCycle.repeatedOwners.card=1 := by omega
    exact b15_long_cap_one_repeat_false D S G hB hd P hr1

end LongCap

variable (D : StrictVoronoiCover)

theorem b15_seven_wheel_no_long (hB : D.B=15) (hd : D.rootDegree=7) :
    D.longChordStarts.card=0 := by
  by_contra hn
  obtain ⟨a,ha⟩:=Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨P⟩:=D.b15_long_cap_exists hB a ((D.mem_longChordStarts a).mp ha)
  exact P.full_seven_wheel_false hB hd

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover

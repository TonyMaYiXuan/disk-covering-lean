module

public import DiskCovering.N23.Lower.Classification.NormalOrdinaryResource
public import DiskCovering.N23.Lower.Classification.NormalSevenCapCredit
public import DiskCovering.N23.Lower.Classification.OneCapEndpointGeometry
public import DiskCovering.N23.Lower.Classification.B15SevenWheelCaps

@[expose] public section

/-! A zero-repeat seven-wheel cannot have a short cap with at most one
selected endpoint.  The sole selected ordinary packet is coupled to all
three original cap arcs by the same endpoint's 1U and 3U reaches.  No cap
tip is deleted and no new diagonal or circumcentre is postulated. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (U gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity DiskCovering.N23.Lower.Classification.B15ShortEars
open DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar OriginEarStar.NormalOwnerGrouping
open scoped BigOperators Classical
noncomputable section

namespace OriginEarStar.NormalOwnerGrouping.Data
variable {D : StrictVoronoiCover} {S : OriginStar D} (G : DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.NormalOwnerGrouping.Data D S)

theorem one_cap_ordinary_price (hr : G.repeatCount=0) (o : Fin D.B)
    (ho : o∈G.usedOwners) : G.ownerNet (1/8 : ℝ) o+(Energy.Analytic.RadialStrictVoronoiCover.arc D) o≤3317/20000 := by
  let p : G.SingleOwner:=⟨o,Finset.mem_sdiff.mpr ⟨ho,G.seven_no_repeated_owner hr o⟩⟩
  rw [show G.ownerNet (1/8 : ℝ) o=G.singleNet (1/8 : ℝ) p from G.ownerNet_single _ p]
  have ht:=edgeTurn_le_edgeView D S (G.single p).val
  have hc:=normal_capacity D S (G.single p)
  have ho' : D.supportOwner (normalIndex D S (G.single p).val (G.single p).property)=o :=
    G.single_owner p
  rw [ho'] at hc
  have hp:=DiskCovering.N23.Lower.Geometry.OneCapPriceInput.ordinary_bound
    (D.physical_arc o) (edgePhase_mem D S (G.single p).val)
  change edgeView D S (G.single p).val≤E U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o)
    (edgePhase D S (G.single p).val) at hc
  unfold singleNet
  linarith only [ht,hc,hp]

/-- This internal result uses the actual grouping, not a new cap model.
Its hypotheses are all discharged below from the physical seven-wheel. -/
theorem one_cap_small_inter_impossible (hB : D.B=15)
    (hq : D.outsideCentral.card=0) (hn : G.normalCount=7) (hr : G.repeatCount=0)
    {a : Fin D.B} (ha : a∈D.shortEarStarts)
    (hj : (G.exceptionalOwners (window a)).card≤1) : False := by
  have hu : G.usedOwners.card=7 := by
    have h:=G.used_count
    rw [hn,hr] at h
    omega
  have hk : (window a).card=3 := by
    rw [←DiskCovering.N23.Lower.Classification.B15Caps.short_window_eq,D.ownerArcBlock_card hB a 3 (by omega)]
  have hb:=G.ordinary_resource_budget (η:=(1/8 : ℝ)) (C:=(3317/20000 : ℝ))
    (by norm_num) (fun o ho=>G.one_cap_ordinary_price hr o ho) (window a)
  by_cases hzero : (G.exceptionalOwners (window a)).card=0
  · have he : G.exceptionalOwners (window a)=∅:=Finset.card_eq_zero.mp hzero
    have harc:=(D.short_ear_block_short hB ha).le
    rw [he,Finset.card_empty,Finset.sum_empty,hu,hk] at hb
    simp only [hB] at hb
    norm_num [gapCap] at hb
    linarith only [hb,harc]
  · have hone : (G.exceptionalOwners (window a)).card=1 := by omega
    obtain ⟨o,ho⟩:=Finset.card_eq_one.mp hone
    have hom : o∈G.exceptionalOwners (window a) := by rw [ho];simp
    have hou : o∈G.usedOwners:=(Finset.mem_inter.mp hom).1
    have hends : o=a ∨ o=advance a 2 := by
      simpa only [Finset.mem_insert,Finset.mem_singleton] using
        G.short_cap_exceptional_subset hq ha hom
    let p : G.SingleOwner:=⟨o,Finset.mem_sdiff.mpr ⟨hou,G.seven_no_repeated_owner hr o⟩⟩
    have howner : D.supportOwner (normalIndex D S (G.single p).val (G.single p).property)=o :=
      G.single_owner p
    have hf : D.supportOwner (normalIndex D S (G.single p).val (G.single p).property)=a ∨
        D.supportOwner (normalIndex D S (G.single p).val (G.single p).property)=advance a 2 := by
      rw [howner]
      exact hends
    have hgeom:=normal_one_cap_joint_bound D S hB ha (G.single p) hf
    have hnet : G.ownerNet (1/8 : ℝ) o+(∑ j∈window a,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)≤27223/100000 := by
      rw [show G.ownerNet (1/8 : ℝ) o=G.singleNet (1/8 : ℝ) p from G.ownerNet_single _ p]
      unfold singleNet
      exact hgeom
    rw [ho,Finset.card_singleton,Finset.sum_singleton,hu,hk] at hb
    simp only [hB] at hb
    norm_num [gapCap] at hb
    linarith only [hb,hnet]

end OriginEarStar.NormalOwnerGrouping.Data

variable (D : StrictVoronoiCover)

/-- Every short cap in the remaining zero-repeat seven-wheel has two
selected original endpoints, so its actual base is a unit fan. -/
theorem b15_zero_repeat_short_cap_unit_fan
    (hB : D.B=15) (hd : D.rootDegree=7)
    (hr : D.centralAngularCycle.repeatedOwners.card=0)
    {a : Fin D.B} (ha : a∈D.shortEarStarts) :
    ∃ i : Fin D.centralBoundary.size,∃ k : Fin (D.fanLength i),D.fanLength i=1 ∧
      ({a,advance a 2} : Finset (Fin D.B))=
        {D.fanOwner (D.fifteen_owner_central_counts hB).2.2 i k.castSucc,
          D.fanOwner (D.fifteen_owner_central_counts hB).2.2 i k.succ} := by
  let S:=D.chosenOriginStar
  let hq:=(D.fifteen_owner_central_counts hB).2.2
  let G:=b15NormalGroupingOfFanPosition D S hB hd hq
    (D.b15_fanPosition_injective hB hq)
  have hn : G.normalCount=7:=(b15_seven_wheel_normal_count D S hB hd).1
  have hfull : Fintype.card (Charge D S)=D.centralBoundary.size := by
    have hcard:=b15_seven_wheel_normal_count D S hB hd
    rw [charge_card D S,hcard.1,hcard.2,D.centralBoundary_size,
      (D.fifteen_owner_central_counts hB).1]
  have hrepeat : G.repeatCount=0 := by
    change (selectedRepeatedOwners D S G.shell_neighbors).card=0
    rw [OriginEarStar.NormalOwnerGrouping.complete_repeated_card D S G.shell_neighbors hfull,hr]
  have hselected : ∀ o∈G.usedOwners,∃ j,D.supportOwner j=o := by
    intro o ho
    obtain ⟨c,_,hc⟩:=Finset.mem_image.mp ho
    exact ⟨chargeEdge D S G.shell_neighbors c,hc⟩
  have hinter : 1<(G.usedOwners∩window a).card := by
    by_contra hh
    exact G.one_cap_small_inter_impossible hB hq hn hrepeat ha (le_of_not_gt hh)
  exact D.short_ear_base_fan_one_of_two_selected_no_long hB hq
    (D.b15_seven_wheel_no_long hB hd) G.usedOwners hselected ha hinter

namespace B15Ear
variable {D} (P : D.B15Ear)

include P in
/-- A positive fan word has no NN packet, derived from the actual
paired faces and their actual intervening zero fan. -/
theorem seven_wheel_positive_fans_no_repeat (S : OriginStar D) (hd : D.rootDegree=7)
    (hf : ∀ i : Fin D.centralBoundary.size,0<D.fanLength i) :
    D.centralAngularCycle.repeatedOwners.card=0 := by
  let G:=P.normalGrouping S hd
  have he : G.repeatedOwners=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro o ho
    let p : G.PairOwner:=⟨o,ho⟩
    have hz:=(G.pair p).zero_middle (D.fifteen_owner_central_counts P.boundary).2.2
    have hp:=hf (G.pair p).nextIndex
    rw [hz] at hp
    omega
  have hc : G.repeatCount=0 := by
    change G.repeatedOwners.card=0
    rw [he,Finset.card_empty]
  rw [P.normalGrouping_repeatCount S hd] at hc
  exact hc

include P in
theorem seven_wheel_all_two_impossible (hd : D.rootDegree=7)
    (hf : ∀ i : Fin D.centralBoundary.size,D.fanLength i=2) : False := by
  have hr:=P.seven_wheel_positive_fans_no_repeat D.chosenOriginStar hd
    (fun i=>by rw [hf i];omega)
  have ha : P.index 0∈D.shortEarStarts := by
    apply (D.mem_shortEarStarts _).2
    exact ⟨P.cap,P.cap_outer,P.capOwners_indices.symm.trans P.capOwners_window⟩
  obtain ⟨i,k,hi,_⟩:=D.b15_zero_repeat_short_cap_unit_fan P.boundary hd hr ha
  have hh:=hf i
  omega

end B15Ear

/-- The previously outstanding one-cap all-two fan word is excluded
in its entire actual geometry; no 117-rod search or diagonal flip. -/
theorem b15_single_cap_seven_wheel_all_two_impossible
    (hB : D.B=15) (hc : D.capCount=1) (hd : D.rootDegree=7)
    (hf : ∀ i : Fin D.centralBoundary.size,D.fanLength i=2) : False := by
  obtain ⟨P⟩:=D.b15_ear_exists hB hc
  exact P.seven_wheel_all_two_impossible hd hf

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover

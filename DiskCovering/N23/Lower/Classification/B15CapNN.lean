module

public import DiskCovering.N23.Lower.Classification.B15CapSupport
public import DiskCovering.N23.Lower.Classification.NormalCapBudget
public import DiskCovering.N23.Lower.Classification.R1EarEnergy

@[expose] public section

/-! A real R2 subbranch is closed by the common-owner NN geometry and
the original cap arc. A single-cap seven-wheel with two repeated physical
supporters cannot put its cap base in a fan of length at least two.
The two repeated fibers are derived from the original angular cycle;
the cap endpoint exclusion is derived from the actual collar.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar OriginEarStar.NormalOwnerGrouping
open scoped BigOperators Classical
noncomputable section

namespace B15Ear
variable {D : StrictVoronoiCover} (P : D.B15Ear) (S : OriginStar D)

include P in
theorem seven_wheel_normal_count (hd : D.rootDegree=7) :
    Fintype.card (NormalFace D S)=7 ∧ Fintype.card (PatchFace D S)=0 := by
  have hz:=(D.fifteen_owner_central_counts P.boundary).2.1
  have hs:=(D.fifteen_owner_central_counts P.boundary).1
  have hface : Fintype.card (Face D S)=7 := by
    rw [←r1_rootDegree_eq_star D S hz]
    exact hd
  have hsplit:=Fintype.card_congr (faceSplit D S)
  simp only [Fintype.card_sum] at hsplit
  have hports:=charge_count D S (single_deep_shell_neighbors D S hz)
  rw [hs] at hports
  omega

include P in
theorem normalGrouping (hd : D.rootDegree=7) : OriginEarStar.NormalOwnerGrouping.Data D S := {
  shell_neighbors:=single_deep_shell_neighbors D S (D.fifteen_owner_central_counts P.boundary).2.1
  no_patch:=(P.seven_wheel_normal_count S hd).2
  collision:=normalPair_of_collision_b15_ear D S P _
    (D.fifteen_owner_central_counts P.boundary).2.2 }

theorem normalGrouping_normalCount (hd : D.rootDegree=7) :
    (P.normalGrouping S hd).normalCount=7 := (P.seven_wheel_normal_count S hd).1

theorem normalGrouping_repeatCount (hd : D.rootDegree=7) :
    (P.normalGrouping S hd).repeatCount=D.centralAngularCycle.repeatedOwners.card := by
  apply OriginEarStar.NormalOwnerGrouping.complete_repeated_card D S
  have hcard:=P.seven_wheel_normal_count S hd
  rw [charge_card D S,hcard.1,hcard.2,D.centralBoundary_size,
    (D.fifteen_owner_central_counts P.boundary).1]

theorem normalGrouping_two_counts (hd : D.rootDegree=7)
    (hr : D.centralAngularCycle.repeatedOwners.card=2) :
    Fintype.card (P.normalGrouping S hd).SingleOwner=3 ∧
      Fintype.card (P.normalGrouping S hd).PairOwner=2 ∧
      (P.normalGrouping S hd).usedOwners.card=5 := by
  let G:=P.normalGrouping S hd
  have hn : G.normalCount=7:=P.normalGrouping_normalCount S hd
  have hd' : G.repeatCount=2:=(P.normalGrouping_repeatCount S hd).trans hr
  have hp:=G.pair_type_count
  have hs:=G.single_pair_count
  have hu:=G.used_count
  omega

include S in
theorem two_repeated_base_large_false (hd : D.rootDegree=7)
    (hr : D.centralAngularCycle.repeatedOwners.card=2)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i))
    (hbase : P.fanOwner (D.fifteen_owner_central_counts P.boundary).2.2 i k.castSucc=0)
    (hlarge : 2≤D.fanLength i) : False := by
  let G:=P.normalGrouping S hd
  let hq:=(D.fifteen_owner_central_counts P.boundary).2.2
  have hselected : ∀ o∈G.usedOwners,∃ j,D.supportOwner j=o := by
    intro o ho
    obtain ⟨c,_,hc⟩:=Finset.mem_image.mp ho
    exact ⟨chargeEdge D S G.shell_neighbors c,hc⟩
  have hinter:=P.cap_selected_card_le_one hq i k hbase hlarge G.usedOwners hselected
  have hcounts:=P.normalGrouping_two_counts S hd hr
  have hs : Fintype.card G.SingleOwner=3:=hcounts.1
  have hp : Fintype.card G.PairOwner=2:=hcounts.2.1
  have hu : G.usedOwners.card=5:=hcounts.2.2
  rcases G.cap_budget_cases P.capOwners P.capOwners_card hinter P.capOwners_arc.le with h | h | h
  all_goals
    dsimp only [OriginEarStar.NormalOwnerGrouping.Data.emptyCapBudget,OriginEarStar.NormalOwnerGrouping.Data.singleCapBudget,
      OriginEarStar.NormalOwnerGrouping.Data.pairCapBudget,OriginEarStar.NormalOwnerGrouping.Data.baseCost] at h
    simp only [P.boundary,hs,hp,hu] at h
    norm_num [DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceInput.CE,DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceInput.CH,
      DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceInput.eta,gapCap] at h

include S in
/-- The remaining base-fan value is a conclusion about the actual
distinguished OOI face, not an added model condition. -/
theorem two_repeated_base_fan_eq_one (hd : D.rootDegree=7)
    (hr : D.centralAngularCycle.repeatedOwners.card=2)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i))
    (hbase : P.fanOwner (D.fifteen_owner_central_counts P.boundary).2.2 i k.castSucc=0) :
    D.fanLength i=1 := by
  have hpos:=k.isLt
  by_contra h
  exact P.two_repeated_base_large_false S hd hr i k hbase (by omega)

end B15Ear

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover

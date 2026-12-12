module

public import DiskCovering.N23.Lower.Classification.R1CapSingleCollision
public import DiskCovering.N23.Lower.Classification.R1DoubleCollision
public import DiskCovering.N23.Lower.Geometry.CapEndpointStrongPriceInput

@[expose] public section

/-! A repeated normal packet at a cap endpoint keeps its original two
face phases.  Its merged endpoint phase is bounded by half their sum,
and its radial lower bound uses the full circle footprint of that same
physical owner. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U U_pos gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open DiskCovering.N23.Lower.Geometry DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceInput
open scoped BigOperators Classical
noncomputable section

namespace NormalPair
variable {D : StrictVoronoiCover} {S : OriginStar D} (P : NormalPair D S)

/-- The two ordinary phases are deducted before the merged phase is
used.  Both root-star faces and all three shallow points are unchanged.
-/
theorem full_footprint_net_bound {η : ℝ} (hη : 0≤η) :
    edgeTurn D S P.left.val+edgeTurn D S P.right.val-
      η*(edgePhase D S P.left.val+edgePhase D S P.right.val)≤
    Ecore (radialT U (D.ownerFootprint P.owner)/2) (Real.pi*P.delta)-2*η*P.delta := by
  rw [P.left_turn,P.right_turn,P.left_phase,P.right_phase]
  have hT : 3<radialT U (D.ownerFootprint P.owner):=
    (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial (D.ownerFootprint_physical P.owner)).2.2.1
  exact DiskCovering.N23.Lower.Geometry.NNGeometry.net_two_turn_bound U_pos hT hη P.first_in_owner_disk
    P.middle_in_owner_disk P.last_in_owner_disk (D.ownerFootprint_radial P.owner)
    P.first_chord P.last_chord

end NormalPair

variable (D : StrictVoronoiCover) (S : OriginStar D)

/-- One ordinary packet and one genuine repeated packet at the two cap
endpoints.  The orientation of the cap endpoints can be either order;
the NN path itself retains its actual orientation and its two phases.
-/
theorem normal_pair_cap_net (C : D.B14Ear) (f : NormalFace D S)
    (P : NormalPair D S)
    (howners :
      (D.supportOwner (normalIndex D S f.val f.property)=C.index 0 ∧ P.owner=C.index 2) ∨
      (D.supportOwner (normalIndex D S f.val f.property)=C.index 2 ∧ P.owner=C.index 0)) :
    edgeTurn D S f.val+edgeTurn D S P.left.val+edgeTurn D S P.right.val-
      (23/100 : ℝ)*(edgePhase D S f.val+edgePhase D S P.left.val+
        edgePhase D S P.right.val)+(∑ j∈C.capIndices,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)<9073483567/25000000000 := by
  have ht:=edgeTurn_le_edgeView D S f.val
  have hn:=normal_full_footprint_capacity D S f
  have hp:=P.full_footprint_net_bound (show (0 : ℝ)≤23/100 by norm_num)
  have hm:=DiskCovering.N23.Lower.Geometry.CapEndpointStrongPriceInput.mixed_endpoint_bound
    (D.ownerFootprint_physical (D.supportOwner (normalIndex D S f.val f.property)))
    (D.ownerFootprint_physical P.owner) (edgePhase_mem D S f.val) P.delta_mem
  have hcap : (∑ j∈C.capIndices,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)≤
      D.ownerEndpointAllowance (D.supportOwner (normalIndex D S f.val f.property))+
        D.ownerEndpointAllowance P.owner := by
    rcases howners with ⟨hf,hp⟩ | ⟨hf,hp⟩
    · rw [hf,hp]
      exact C.cap_endpoint_allowance
    · rw [hf,hp,add_comm]
      exact C.cap_endpoint_allowance
  dsimp only [ownerEndpointAllowance,ownerFootprint,
    DiskCovering.N23.Lower.Geometry.CapEndpointGeometry.endpointAllowance] at hn hp hm hcap
  linarith only [ht,hn,hp,hm,hcap]

/-- The one-base-face case is now closed whether the unique repeated
owner lies outside the cap or at either of its two endpoint owners.
The single cap tip remains in the original three-arc sum in every case.
-/
theorem r1_one_collision_cap_base_one_impossible (C : D.B14Ear)
    (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hq : D.outsideCentral.card=0) (hfull : Fintype.card (Charge D S)=8)
    (hp : Fintype.card (PatchFace D S)=0)
    (hr : D.centralAngularCycle.repeatedOwners.card=1)
    (hf : D.fanLength (C.baseFan hq)=1) : False := by
  let G:=b14NormalGrouping D S C.boundary (single_deep_shell_neighbors D S hz) hq hp
  have hfull' : Fintype.card (Charge D S)=D.centralBoundary.size := by
    rw [hfull,D.centralBoundary_size,hs]
  have hn : G.normalCount=8 := by
    have h:=charge_card D S
    rw [hp,hfull] at h
    change Fintype.card (NormalFace D S)=8
    omega
  have hd : G.repeatCount=1 := by
    change (selectedRepeatedOwners D S G.shell_neighbors).card=1
    rw [NormalOwnerGrouping.complete_repeated_card D S G.shell_neighbors hfull',hr]
  have hpair : Fintype.card G.PairOwner=1:=G.pair_type_count.trans hd
  have hsingle : Fintype.card G.SingleOwner=6 := by
    have h:=G.single_pair_count
    rw [hn,hpair] at h
    omega
  have hused : G.usedOwners.card=7 := by
    have h:=G.used_count
    rw [hn,hd] at h
    omega
  have hu:=b14_cap_endpoints_used D S C hs G.shell_neighbors hq hfull hf
  have hi:=b14_one_fan_cap_intersection D S C hs G.shell_neighbors hq hfull hf
  have unique {a b : Fin D.B} (ha : a∈G.repeatedOwners) (hb : b∈G.repeatedOwners) : a=b := by
    obtain ⟨o,ho⟩:=Finset.card_eq_one.mp (show G.repeatedOwners.card=1 from hd)
    rw [ho] at ha hb
    exact (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm
  have exclude (a : G.SingleOwner) (b : G.PairOwner)
      (hends : (a.val=C.index 0 ∧ b.val=C.index 2) ∨
        (a.val=C.index 2 ∧ b.val=C.index 0)) : False := by
    have ho :
        (D.supportOwner (normalIndex D S (G.single a).val (G.single a).property)=C.index 0 ∧
          (G.pair b).owner=C.index 2) ∨
        (D.supportOwner (normalIndex D S (G.single a).val (G.single a).property)=C.index 2 ∧
          (G.pair b).owner=C.index 0) := by
      rcases hends with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · exact Or.inl ⟨(G.single_owner a).trans ha,(G.pair_owner b).trans hb⟩
      · exact Or.inr ⟨(G.single_owner a).trans ha,(G.pair_owner b).trans hb⟩
    have hgeom:=normal_pair_cap_net D S C (G.single a) (G.pair b) ho
    have hjoint : G.ownerNet (eta : ℝ) a.val+G.ownerNet (eta : ℝ) b.val+
        (∑ o∈C.capIndices,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)<9073483567/25000000000 := by
      rw [G.ownerNet_single,G.ownerNet_pair]
      unfold NormalOwnerGrouping.Data.singleNet NormalOwnerGrouping.Data.pairNet
      norm_num only [eta,Rat.cast_div,Rat.cast_ofNat]
      linarith only [hgeom]
    have hinter : G.usedOwners∩C.capIndices={a.val,b.val} := by
      rcases hends with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · rw [ha,hb]
        exact hi
      · rw [ha,hb,Finset.pair_comm]
        exact hi
    have hbudget:=G.selected_cap_two_joint_budget C.capIndices C.capIndices_card
      (G.single_pair_ne a b) (Finset.mem_sdiff.mp a.property).1
      (G.repeated_subset_used b.property) hinter hjoint
    have hca : G.ownerCost a.val=(CE : ℝ) := by
      simp only [NormalOwnerGrouping.Data.ownerCost,ite_eq_right (Finset.mem_sdiff.mp a.property).2]
    have hcb : G.ownerCost b.val=(CH : ℝ) := by
      simp only [NormalOwnerGrouping.Data.ownerCost,ite_eq_left b.property]
    rw [hca,hcb] at hbudget
    simp only [NormalOwnerGrouping.Data.baseCost,hsingle,hpair,hused,C.boundary] at hbudget
    norm_num [CE,CH,eta,gapCap] at hbudget
  by_cases h0 : C.index 0∈G.repeatedOwners
  · have h2 : C.index 2∉G.repeatedOwners := by
      intro h2
      exact C.index_injective.ne (by decide : (0 : Fin 14)≠2) (unique h0 h2)
    let a : G.SingleOwner:=⟨C.index 2,Finset.mem_sdiff.mpr ⟨hu.2,h2⟩⟩
    let b : G.PairOwner:=⟨C.index 0,h0⟩
    exact exclude a b (Or.inr ⟨rfl,rfl⟩)
  · by_cases h2 : C.index 2∈G.repeatedOwners
    · let a : G.SingleOwner:=⟨C.index 0,Finset.mem_sdiff.mpr ⟨hu.1,h0⟩⟩
      let b : G.PairOwner:=⟨C.index 2,h2⟩
      exact exclude a b (Or.inl ⟨rfl,rfl⟩)
    · exact r1_one_collision_ordinary_cap_impossible D S C hs hz hq hfull hp hr hf h0 h2

include S in
/-- A true one-cap complete eight-wheel with exactly one repeated
supporting owner is impossible. The larger cap-base fan was excluded
separately from actual cap compression; the remaining single-face base
is now excluded by the coupled ordinary/repeated endpoint geometry.
-/
theorem r1_one_cap_eight_wheel_one_repeat_impossible (C : D.B14Ear)
    (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hq : D.outsideCentral.card=0) (hd : D.rootDegree=8)
    (hr : D.centralAngularCycle.repeatedOwners.card=1) : False := by
  have hn : Fintype.card (Face D S)=8 := by
    rw [←r1_rootDegree_eq_star D S hz,hd]
  have hc:=charge_count D S (single_deep_shell_neighbors D S hz)
  rw [hs] at hc
  have hsum:=Fintype.card_congr (faceSplit D S)
  simp only [Fintype.card_sum] at hsum
  have he:=charge_card D S
  have hp : Fintype.card (PatchFace D S)=0:=by omega
  have hfull : Fintype.card (Charge D S)=8:=by omega
  have hf:=r1_one_collision_baseFan_one D S C hs hz hq hd hr
  exact r1_one_collision_cap_base_one_impossible D S C hs hz hq hfull hp hr hf

include S in
/-- The surviving one-cap full eight-wheel has no repeated physical
supporter. This statement keeps the distinct-support branch as an actual
remaining R1 subdomain; it does not claim that R1 is fully excluded.
-/
theorem r1_one_cap_eight_wheel_no_repeat (C : D.B14Ear)
    (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hq : D.outsideCentral.card=0) (hd : D.rootDegree=8) :
    D.centralAngularCycle.repeatedOwners.card=0 := by
  have hle:=r1_eight_wheel_repeated_le_one D S C.boundary hs hz hq hd
  by_contra hzero
  exact r1_one_cap_eight_wheel_one_repeat_impossible D S C hs hz hq hd (by omega)

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar

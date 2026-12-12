module

public import DiskCovering.N23.Lower.Classification.NormalOrdinaryResource
public import DiskCovering.N23.Lower.Classification.R1CapMixedEndpoint
public import DiskCovering.N23.Lower.Classification.R1OneCapEndpointGeometry

@[expose] public section

/-! The one-endpoint 3U footprint also closes the non-unit cap-base
part of the complete B14 eight-wheel. The phase price is the original
23/100, and the ordinary price is unchanged. No additional ordinary
certificate is needed. The cap retains all three original owners.

The conclusion is a necessary unit-base condition. It does not assert
that the remaining common-root unit-base geometry is impossible.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceInput
open scoped BigOperators Classical
noncomputable section

namespace NormalOwnerGrouping.Data
variable {D : StrictVoronoiCover} {S : OriginStar D} (G : DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.NormalOwnerGrouping.Data D S)

theorem eight_zero_repeat_ordinary_price (hr : G.repeatCount=0)
    (o : Fin D.B) (ho : o∈G.usedOwners) :
    G.ownerNet (eta : ℝ) o+(Energy.Analytic.RadialStrictVoronoiCover.arc D) o≤(CE : ℝ) := by
  have he : G.repeatedOwners=∅:=Finset.card_eq_zero.mp hr
  have hn : o∉G.repeatedOwners := by rw [he];simp
  let p : G.SingleOwner:=⟨o,Finset.mem_sdiff.mpr ⟨ho,hn⟩⟩
  rw [show G.ownerNet (eta : ℝ) o=G.singleNet (eta : ℝ) p from G.ownerNet_single _ p]
  have hp:=G.single_net_price p
  linarith only [hp]

/-- This is the actual eight-face resource identity, with a short cap
intersecting the physical selected set in at most one owner. -/
theorem eight_one_cap_small_inter_impossible (C : D.B14Ear)
    (hq : D.outsideCentral.card=0) (hn : G.normalCount=8) (hr : G.repeatCount=0)
    (hj : (G.exceptionalOwners C.capIndices).card≤1) : False := by
  have hu : G.usedOwners.card=8 := by
    have h:=G.used_count
    rw [hn,hr] at h
    omega
  have hb:=G.ordinary_resource_budget (η:=(eta : ℝ)) (C:=(CE : ℝ))
    (by norm_num [eta]) (fun o ho=>G.eight_zero_repeat_ordinary_price hr o ho) C.capIndices
  by_cases hzero : (G.exceptionalOwners C.capIndices).card=0
  · have he : G.exceptionalOwners C.capIndices=∅:=Finset.card_eq_zero.mp hzero
    have harc:=C.capIndices_arc_short
    rw [he,Finset.card_empty,Finset.sum_empty,hu,C.capIndices_card] at hb
    simp only [C.boundary] at hb
    norm_num [CE,eta,gapCap] at hb
    linarith only [hb,harc]
  · have hone : (G.exceptionalOwners C.capIndices).card=1 := by omega
    obtain ⟨o,ho⟩:=Finset.card_eq_one.mp hone
    have hom : o∈G.exceptionalOwners C.capIndices := by rw [ho];simp
    have hou : o∈G.usedOwners:=(Finset.mem_inter.mp hom).1
    have hoc : o∈C.capIndices:=(Finset.mem_inter.mp hom).2
    have htip:=b14_tip_not_selected D S C G.shell_neighbors hq
    have hends : o=C.index 0 ∨ o=C.index 2 := by
      rcases (show o=C.index 0 ∨ o=C.index 1 ∨ o=C.index 2 by
        simpa only [DiskCovering.N23.Lower.Classification.StrictVoronoiCover.B14Ear.capIndices,Finset.mem_insert,Finset.mem_singleton] using hoc)
        with h0 | h1 | h2
      · exact Or.inl h0
      · subst o
        exact (htip hou).elim
      · exact Or.inr h2
    have hempty : G.repeatedOwners=∅:=Finset.card_eq_zero.mp hr
    have hnot : o∉G.repeatedOwners := by rw [hempty];simp
    let p : G.SingleOwner:=⟨o,Finset.mem_sdiff.mpr ⟨hou,hnot⟩⟩
    have howner : D.supportOwner (normalIndex D S (G.single p).val (G.single p).property)=o :=
      G.single_owner p
    have hf : D.supportOwner (normalIndex D S (G.single p).val (G.single p).property)=C.index 0 ∨
        D.supportOwner (normalIndex D S (G.single p).val (G.single p).property)=C.index 2 := by
      rw [howner]
      exact hends
    have hgeom:=normal_eight_one_cap_joint_bound D S C (G.single p) hf
    have hnet : G.ownerNet (eta : ℝ) o+(∑ j∈C.capIndices,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)≤24533/100000 := by
      rw [show G.ownerNet (eta : ℝ) o=G.singleNet (eta : ℝ) p from G.ownerNet_single _ p]
      simpa only [singleNet,eta,Rat.cast_div,Rat.cast_ofNat] using hgeom
    rw [ho,Finset.card_singleton,Finset.sum_singleton,hu,C.capIndices_card] at hb
    simp only [C.boundary] at hb
    norm_num [CE,eta,gapCap] at hb hnet
    linarith only [hb,hnet]

end NormalOwnerGrouping.Data

variable (D : StrictVoronoiCover) (S : OriginStar D)
include S

/-- Every actual B14 one-cap full eight-wheel has a unit cap-base fan.
The prior complete repeated-owner exclusions are used first, so this
public result has no zero-repeat hypothesis left to its caller. -/
theorem r1_one_cap_eight_wheel_unit_base (C : D.B14Ear)
    (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hq : D.outsideCentral.card=0) (hd : D.rootDegree=8) :
    D.fanLength (C.baseFan hq)=1 := by
  have hface : Fintype.card (Face D S)=8 := by
    rw [←r1_rootDegree_eq_star D S hz,hd]
  have hcharge:=charge_count D S (single_deep_shell_neighbors D S hz)
  rw [hs] at hcharge
  have hsplit:=Fintype.card_congr (faceSplit D S)
  simp only [Fintype.card_sum] at hsplit
  have he:=charge_card D S
  have hp : Fintype.card (PatchFace D S)=0 := by omega
  have hfull : Fintype.card (Charge D S)=8 := by omega
  let G:=b14NormalGrouping D S C.boundary (single_deep_shell_neighbors D S hz) hq hp
  have hn : G.normalCount=8 := by
    change Fintype.card (NormalFace D S)=8
    omega
  have hfull' : Fintype.card (Charge D S)=D.centralBoundary.size := by
    rw [hfull,D.centralBoundary_size,hs]
  have hr : G.repeatCount=0 := by
    change (selectedRepeatedOwners D S G.shell_neighbors).card=0
    rw [NormalOwnerGrouping.complete_repeated_card D S G.shell_neighbors hfull']
    exact r1_one_cap_eight_wheel_no_repeat D S C hs hz hq hd
  have hbase:=C.baseFan_bounds hq
  by_contra hnot
  have htwo : 2≤D.fanLength (C.baseFan hq) := by omega
  have hj:=b14_baseFan_cap_selected_le_one D S C G.shell_neighbors hq htwo
  have hinter : (G.exceptionalOwners C.capIndices).card≤1 := by
    change (G.usedOwners ∩ C.capIndices).card ≤ 1
    rw [Finset.inter_comm]
    exact hj
  exact G.eight_one_cap_small_inter_impossible C hq hn hr hinter

theorem r1_one_cap_eight_wheel_nonunit_impossible (C : D.B14Ear)
    (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hq : D.outsideCentral.card=0) (hd : D.rootDegree=8)
    (hunit : D.fanLength (C.baseFan hq)≠1) : False :=
  hunit (r1_one_cap_eight_wheel_unit_base D S C hs hz hq hd)

theorem r1_one_cap_eight_wheel_fans_positive (C : D.B14Ear)
    (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hq : D.outsideCentral.card=0) (hd : D.rootDegree=8)
    (i : Fin D.centralBoundary.size) : 0<D.fanLength i := by
  have hr:=r1_one_cap_eight_wheel_no_repeat D S C hs hz hq hd
  have he : D.centralAngularCycle.repeatedOwners=∅:=Finset.card_eq_zero.mp hr
  by_contra hn
  have hi : D.fanLength i=0 := by omega
  have hm:=D.zero_support_repeated hq i hi
  rw [he] at hm
  exact Finset.notMem_empty _ hm

/-- There are at least three original unit fans, not just the unit fan
under the cap. The full excess identity follows from eight positive
fan lengths of total thirteen and uses no catalogue enumeration. -/
theorem r1_one_cap_eight_wheel_unit_fan_excess (C : D.B14Ear)
    (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hq : D.outsideCentral.card=0) (hd : D.rootDegree=8) :
    ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
      (fun i=>D.fanLength i=1)).card=
      3+(∑ i : Fin D.centralBoundary.size, (D.fanLength i - 2)) := by
  have hsize : D.centralBoundary.size=8:=D.centralBoundary_size.trans hs
  have hsum:=C.fanLength_sum hq
  have hpoint (i : Fin D.centralBoundary.size) :
      D.fanLength i+(if D.fanLength i=1 then 1 else 0)=2+(D.fanLength i-2) := by
    have hp:=r1_one_cap_eight_wheel_fans_positive D S C hs hz hq hd i
    split_ifs <;> omega
  have hones : (∑ i : Fin D.centralBoundary.size,if D.fanLength i=1 then 1 else 0)=
      ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
        (fun i=>D.fanLength i=1)).card := by simp
  have htwo : (∑ _i : Fin D.centralBoundary.size,(2 : ℕ))=16 := by simp [hsize]
  have he :
      13 + ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
        (fun i => D.fanLength i = 1)).card = 16 + (∑ i : Fin D.centralBoundary.size, (D.fanLength i - 2)) := by
    simpa only [Finset.sum_add_distrib, hones, htwo, hsum] using
      (Finset.sum_congr (show Finset.univ = (Finset.univ : Finset (Fin D.centralBoundary.size)) from rfl)
        (fun i _ => hpoint i))
  omega

theorem r1_one_cap_eight_wheel_three_unit_fans (C : D.B14Ear)
    (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hq : D.outsideCentral.card=0) (hd : D.rootDegree=8) :
    3≤((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
      (fun i=>D.fanLength i=1)).card := by
  rw [r1_one_cap_eight_wheel_unit_fan_excess D S C hs hz hq hd]
  omega

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar

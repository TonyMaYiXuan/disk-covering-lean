module

public import DiskCovering.N23.Lower.Classification.CapEndpointGeometry

@[expose] public section

/-! A complete eight-wheel with one repeated original supporter cannot
place that repeated supporter away from both endpoint owners of a true
outer cap.  The two endpoint normal packets and the three cap arcs use
the joint physical endpoint estimate.  The remaining five used owners
are disjoint from all three original cap owners, so the fourteen-owner
circle resource is preserved exactly. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity
open DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceInput
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

namespace NormalOwnerGrouping.Data
variable {D S} (G : DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.NormalOwnerGrouping.Data D S)

/-- Remove two different actual selected cap owners simultaneously.
The input is their joint net capacity plus the whole cap arc.  No cap
arc is separately replaced by its maximum in this resource identity. -/
theorem selected_cap_two_joint_budget (K : Finset (Fin D.B)) (hk : K.card=3)
    {a b : Fin D.B} (hab : a≠b) (ha : a∈G.usedOwners) (hb : b∈G.usedOwners)
    (hinter : G.usedOwners∩K={a,b}) {β : ℝ}
    (hjoint : G.ownerNet (eta : ℝ) a+G.ownerNet (eta : ℝ) b+
      (∑ o∈K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)<β) :
    1<G.baseCost-G.ownerCost a-G.ownerCost b-1+
      ((D.B : ℝ)-(G.usedOwners.card : ℝ)-1)*(gapCap : ℝ)+β+2*(eta : ℝ) := by
  let T:=(G.usedOwners.erase a).erase b
  have hba : b∈G.usedOwners.erase a:=Finset.mem_erase.mpr ⟨hab.symm,hb⟩
  have hdis : Disjoint T K := by
    apply Finset.disjoint_left.mpr
    intro o ho hok
    obtain ⟨hob,hoa⟩:=Finset.mem_erase.mp ho
    obtain ⟨hoa,hou⟩:=Finset.mem_erase.mp hoa
    have hi : o∈G.usedOwners∩K:=Finset.mem_inter.mpr ⟨hou,hok⟩
    rw [hinter] at hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with hi | hi
    · exact hoa hi
    · exact hob hi
  have hn:=G.owner_net_lower
  have hnA:=Finset.sum_erase_add G.usedOwners (G.ownerNet (eta : ℝ)) ha
  have hnB:=Finset.sum_erase_add (G.usedOwners.erase a) (G.ownerNet (eta : ℝ)) hba
  have hcA:=Finset.sum_erase_add G.usedOwners G.ownerCost ha
  have hcB:=Finset.sum_erase_add (G.usedOwners.erase a) G.ownerCost hba
  rw [G.ownerCost_sum] at hcA
  have hp:=Finset.sum_le_sum (s:=T) (fun o ho=>G.owner_net_price o
    (Finset.mem_erase.mp (Finset.mem_erase.mp ho).2).2)
  rw [Finset.sum_sub_distrib] at hp
  have hArc:=DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.NormalOwnerGrouping.disjoint_arc_lower D T K hdis
  have hcardA : ((G.usedOwners.erase a).card : ℝ)+1=(G.usedOwners.card : ℝ) := by
    exact_mod_cast Finset.card_erase_add_one ha
  have hcardB : (T.card : ℝ)+1=((G.usedOwners.erase a).card : ℝ) := by
    exact_mod_cast Finset.card_erase_add_one hba
  have hcard : (T.card : ℝ)=(G.usedOwners.card : ℝ)-2 := by
    linarith only [hcardA,hcardB]
  rw [hcard,hk] at hArc
  norm_num only [Nat.cast_ofNat] at hArc
  change (∑ o∈T,G.ownerNet (eta : ℝ) o)+G.ownerNet (eta : ℝ) b=
    ∑ o∈G.usedOwners.erase a,G.ownerNet (eta : ℝ) o at hnB
  change (∑ o∈T,G.ownerCost o)+G.ownerCost b=
    ∑ o∈G.usedOwners.erase a,G.ownerCost o at hcB
  linarith only [hn,hnA,hnB,hcA,hcB,hp,hArc,hjoint]

end NormalOwnerGrouping.Data

/-- Both cap endpoints really occur among the selected physical owners
when the actual cap-base fan has one face and the root star is complete.
-/
theorem b14_cap_endpoints_used (C : D.B14Ear) (hs : D.centralShell.card=8)
    (hz : ShellNeighbors D S) (hq : D.outsideCentral.card=0)
    (hfull : Fintype.card (Charge D S)=8)
    (hf : D.fanLength (C.baseFan hq)=1) :
    C.index 0∈selectedUsedOwners D S hz ∧ C.index 2∈selectedUsedOwners D S hz := by
  have hused (i : Fin D.centralBoundary.size) : D.supportOwner i∈selectedUsedOwners D S hz := by
    obtain ⟨c,hc⟩:=(r1_chargeEdge_bijective D S hs hz hfull).2 i
    exact Finset.mem_image.mpr ⟨c,Finset.mem_univ _,congrArg D.supportOwner hc⟩
  have he:=C.baseFan_one_supports hq hf
  constructor
  · rw [←he.1]
    exact hused _
  · rw [←he.2]
    exact hused _

/-- The original cap intersects the selected set in exactly its two
endpoint owners. The tip is an original owner and remains in the cap
resource even though it is not a wheel supporter. -/
theorem b14_one_fan_cap_intersection (C : D.B14Ear) (hs : D.centralShell.card=8)
    (hz : ShellNeighbors D S) (hq : D.outsideCentral.card=0)
    (hfull : Fintype.card (Charge D S)=8)
    (hf : D.fanLength (C.baseFan hq)=1) :
    selectedUsedOwners D S hz∩C.capIndices={C.index 0,C.index 2} := by
  obtain ⟨h0,h2⟩:=b14_cap_endpoints_used D S C hs hz hq hfull hf
  have ht:=b14_tip_not_selected D S C hz hq
  ext o
  constructor
  · intro ho
    obtain ⟨hu,hc⟩:=Finset.mem_inter.mp ho
    simp only [DiskCovering.N23.Lower.Classification.StrictVoronoiCover.B14Ear.capIndices,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · simp
    · exact (ht hu).elim
    · simp
  · intro ho
    simp only [Finset.mem_insert,Finset.mem_singleton] at ho
    rcases ho with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨h0,by simp [DiskCovering.N23.Lower.Classification.StrictVoronoiCover.B14Ear.capIndices]⟩
    · exact Finset.mem_inter.mpr ⟨h2,by simp [DiskCovering.N23.Lower.Classification.StrictVoronoiCover.B14Ear.capIndices]⟩

/-- Six normal singleton packets and one repeated-NN packet cannot
place the repeated owner outside both cap endpoints. This consumes
the actual two-normal-face endpoint bound, not two independent prices.
-/
theorem r1_one_collision_ordinary_cap_impossible (C : D.B14Ear)
    (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hq : D.outsideCentral.card=0) (hfull : Fintype.card (Charge D S)=8)
    (hp : Fintype.card (PatchFace D S)=0)
    (hr : D.centralAngularCycle.repeatedOwners.card=1)
    (hf : D.fanLength (C.baseFan hq)=1)
    (h0 : C.index 0∉selectedRepeatedOwners D S (single_deep_shell_neighbors D S hz))
    (h2 : C.index 2∉selectedRepeatedOwners D S (single_deep_shell_neighbors D S hz)) : False := by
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
  let a : G.SingleOwner:=⟨C.index 0,Finset.mem_sdiff.mpr ⟨hu.1,h0⟩⟩
  let b : G.SingleOwner:=⟨C.index 2,Finset.mem_sdiff.mpr ⟨hu.2,h2⟩⟩
  have hab : a.val≠b.val:=C.index_injective.ne (by decide : (0 : Fin 14)≠2)
  have hcap := two_normal_cap_net D S C (G.single a) (G.single b)
    (G.single_owner a) (G.single_owner b)
  have hjoint : G.ownerNet (eta : ℝ) a.val+G.ownerNet (eta : ℝ) b.val+
      (∑ o∈C.capIndices,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)<1/3 := by
    rw [G.ownerNet_single,G.ownerNet_single]
    unfold NormalOwnerGrouping.Data.singleNet
    norm_num only [eta,Rat.cast_div,Rat.cast_ofNat]
    linarith only [hcap]
  have hinter : G.usedOwners∩C.capIndices={a.val,b.val}:=
    b14_one_fan_cap_intersection D S C hs G.shell_neighbors hq hfull hf
  have hbudget:=G.selected_cap_two_joint_budget C.capIndices C.capIndices_card hab
    hu.1 hu.2 hinter hjoint
  have hca : G.ownerCost a.val=(CE : ℝ) := by
    unfold NormalOwnerGrouping.Data.ownerCost
    exact ite_eq_right (show a.val∉G.repeatedOwners from h0)
  have hcb : G.ownerCost b.val=(CE : ℝ) := by
    unfold NormalOwnerGrouping.Data.ownerCost
    exact ite_eq_right (show b.val∉G.repeatedOwners from h2)
  rw [hca,hcb] at hbudget
  simp only [NormalOwnerGrouping.Data.baseCost,hsingle,hpair,hused,C.boundary] at hbudget
  norm_num [CE,CH,eta,gapCap] at hbudget

include S in
/-- In the remaining actual one-cap, one-repeat full eight-wheel, the
unique repeated physical owner is one of the original cap endpoints.
This is a strict reduction of R1; the endpoint-NN alternative is stated
explicitly and is not identified with the excluded two-normal case. -/
theorem r1_cap_unique_repeat_endpoint (C : D.B14Ear)
    (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hq : D.outsideCentral.card=0) (hd : D.rootDegree=8)
    (hr : D.centralAngularCycle.repeatedOwners.card=1) :
    ∃ j∈D.centralAngularCycle.repeatedOwners,
      D.centralAngularCycle.usedOwner j=C.index 0 ∨
      D.centralAngularCycle.usedOwner j=C.index 2 := by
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
  have hrep : C.index 0∈selectedRepeatedOwners D S (single_deep_shell_neighbors D S hz) ∨
      C.index 2∈selectedRepeatedOwners D S (single_deep_shell_neighbors D S hz) := by
    by_contra h
    obtain ⟨h0,h2⟩:=not_or.mp h
    exact r1_one_collision_ordinary_cap_impossible D S C hs hz hq hfull hp hr hf h0 h2
  have hfull' : Fintype.card (Charge D S)=D.centralBoundary.size := by
    rw [hfull,D.centralBoundary_size,hs]
  rw [←NormalOwnerGrouping.complete_repeated_image D S
    (single_deep_shell_neighbors D S hz) hfull'] at hrep
  rcases hrep with hrep | hrep
  · obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hrep
    exact ⟨j,hj,Or.inl he⟩
  · obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hrep
    exact ⟨j,hj,Or.inr he⟩

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar

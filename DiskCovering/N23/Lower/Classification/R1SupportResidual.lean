module

public import DiskCovering.N23.Lower.Classification.R1AtMostOneZeroFan
public import DiskCovering.N23.Lower.Classification.R1CapCollision
public import DiskCovering.N23.Lower.Classification.R1DoubleCollision
public import DiskCovering.N23.Lower.Classification.LocalEarTriangleCapacity

@[expose] public section

/-! Consume the mixed-carrier exclusion in the actual R1 parent.
Original repeated support slots correspond to real zero fans, also in
the one-cap collar. Thus at most one physical supporter repeats, for
every root degree. The zero-repeat branch has all eight actual charges;
the one-repeat branch has one selected repeated owner and six to eight
actual charges. No residual branch is installed as a theorem of False.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem b14_repeated_slot_zero_exists
    (hB : D.B=14) (hq : D.outsideCentral.card=0)
    (o : Fin D.centralAngularCycle.K)
    (ho : o∈D.centralAngularCycle.repeatedOwners) :
    ∃ i : Fin D.centralBoundary.size,
      D.fanLength i=0 ∧ D.centralSupportSlot i=o := by
  have hm : 2≤(D.centralAngularCycle.supportFiber o).card :=
    (Finset.mem_filter.mp ho).2
  obtain ⟨i,hi,j,hj,hne⟩:=Finset.one_lt_card.mp
    (show 1<(D.centralAngularCycle.supportFiber o).card by omega)
  have hiowner : D.supportOwner i=D.centralAngularCycle.usedOwner o := by
    have hh:=(D.centralAngularCycle.mem_supportFiber i o).mp hi
    exact (D.centralAngularCycle_support i).symm.trans hh
  have hjowner : D.supportOwner j=D.centralAngularCycle.usedOwner o := by
    have hh:=(D.centralAngularCycle.mem_supportFiber j o).mp hj
    exact (D.centralAngularCycle_support j).symm.trans hh
  rcases OriginEarStar.support_collision_zero_b14 D hB hq hne
    (hiowner.trans hjowner.symm) with h|h
  · refine ⟨j,h.2.symm ▸ h.1,?_⟩
    apply D.centralAngularCycle.usedOwner_injective
    exact (D.centralSupportSlot_spec j).trans hjowner
  · refine ⟨i,h.2.symm ▸ h.1,?_⟩
    apply D.centralAngularCycle.usedOwner_injective
    exact (D.centralSupportSlot_spec i).trans hiowner

theorem b14_zero_support_slot_image
    (hB : D.B=14) (hq : D.outsideCentral.card=0) :
    D.zeroFans.image D.centralSupportSlot=D.centralAngularCycle.repeatedOwners := by
  ext o
  constructor
  · intro ho
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp ho
    exact D.zero_support_repeated hq i (Finset.mem_filter.mp hi).2
  · intro ho
    obtain ⟨i,hi,hslot⟩:=D.b14_repeated_slot_zero_exists hB hq o ho
    exact Finset.mem_image.mpr
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,hslot⟩

theorem b14_repeated_support_count_eq_zero_fans
    (hB : D.B=14) (hq : D.outsideCentral.card=0) :
    D.centralAngularCycle.repeatedOwners.card=D.zeroFans.card := by
  rw [←D.b14_zero_support_slot_image hB hq]
  apply Finset.card_image_iff.mpr
  intro i hi j hj he
  exact D.zero_support_injective hq
    (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 he

theorem b14_repeated_support_count_le_one
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hq : D.outsideCentral.card=0) :
    D.centralAngularCycle.repeatedOwners.card≤1 := by
  rw [D.b14_repeated_support_count_eq_zero_fans hB hq]
  exact D.b14_zero_fan_count_le_one hB hs hq

theorem b14_all_fans_positive_of_repeat_zero
    (hq : D.outsideCentral.card=0)
    (hr : D.centralAngularCycle.repeatedOwners.card=0)
    (i : Fin D.centralBoundary.size) : 0<D.fanLength i := by
  apply Nat.pos_of_ne_zero
  intro hi
  have ho:=D.zero_support_repeated hq i hi
  rw [Finset.card_eq_zero.mp hr] at ho
  exact Finset.notMem_empty _ ho

theorem b14_support_injective_of_repeat_zero
    (hB : D.B=14) (hq : D.outsideCentral.card=0)
    (hr : D.centralAngularCycle.repeatedOwners.card=0) :
    Function.Injective D.supportOwner := by
  intro i j he
  exact OriginEarStar.b14_support_equal_after_positive_fans D hB hq i j
    (D.b14_all_fans_positive_of_repeat_zero hq hr _)
    (D.b14_all_fans_positive_of_repeat_zero hq hr _) he

theorem b14_single_repeat_unique_zero
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hq : D.outsideCentral.card=0)
    (hr : D.centralAngularCycle.repeatedOwners.card=1) :
    ∃ z : Fin D.centralBoundary.size,
      D.fanLength z=0 ∧ (∀i,D.fanLength i=0 → i=z) ∧
        D.centralAngularCycle.repeatedOwners={D.centralSupportSlot z} := by
  obtain ⟨o,ho⟩:=Finset.card_eq_one.mp hr
  obtain ⟨z,hz,hslot⟩:=D.b14_repeated_slot_zero_exists hB hq o (by rw [ho];simp)
  exact ⟨z,hz,fun i hi=>D.b14_true_zero_fans_equal hB hs hq i z hi hz,
    by rw [hslot];exact ho⟩

namespace OriginEarStar
variable (S : OriginStar D)

theorem selectedRepeated_count_le_original (hz : ShellNeighbors D S) :
    (selectedRepeatedOwners D S hz).card≤D.centralAngularCycle.repeatedOwners.card := by
  let f : {o : Fin D.B // o∈selectedRepeatedOwners D S hz}→
      {j : Fin D.centralAngularCycle.K // j∈D.centralAngularCycle.repeatedOwners} := fun o=>
    ⟨selectedOwnerSlot D S hz ⟨o.val,(Finset.mem_filter.mp o.property).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((mem_selectedRepeatedOwners D S hz o.val).mp o.property).trans
          (selectedMultiplicity_le_original D S hz ⟨o.val,(Finset.mem_filter.mp o.property).1⟩)⟩⟩
  have hinj : Function.Injective f := by
    intro o p he
    apply Subtype.ext
    have h:=congrArg (fun j=>D.centralAngularCycle.usedOwner j.val) he
    change D.centralAngularCycle.usedOwner (selectedOwnerSlot D S hz _)=
      D.centralAngularCycle.usedOwner (selectedOwnerSlot D S hz _) at h
    simpa only [selectedOwnerSlot_spec] using h
  have hc:=Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_coe] using hc

theorem b14_selected_repeat_count_le_one
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hq : D.outsideCentral.card=0) (hz : ShellNeighbors D S) :
    (selectedRepeatedOwners D S hz).card≤1 :=
  (selectedRepeated_count_le_original D S hz).trans
    (D.b14_repeated_support_count_le_one hB hs hq)

theorem r1_full_charge_of_original_repeat_zero
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hz : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (hr : D.centralAngularCycle.repeatedOwners.card=0) :
    Fintype.card (Charge D S)=8 :=
  r1_selected_full D S hB hs hz
    ((D.b14_support_injective_of_repeat_zero hB hq hr).comp
      (chargeEdge_injective D S (single_deep_shell_neighbors D S hz)))

theorem r1_repeat_zero_chargeEdge_bijective
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hz : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (hr : D.centralAngularCycle.repeatedOwners.card=0) :
    Function.Bijective (chargeEdge D S (single_deep_shell_neighbors D S hz)) :=
  r1_chargeEdge_bijective D S hs (single_deep_shell_neighbors D S hz)
    (r1_full_charge_of_original_repeat_zero D S hB hs hz hq hr)

theorem r1_repeat_zero_all_patches_short
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hz : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (hr : D.centralAngularCycle.repeatedOwners.card=0)
    (f : PatchFace D S) : ShortPatch D S (single_deep_shell_neighbors D S hz) f :=
  full_charge_short_patch D S (single_deep_shell_neighbors D S hz) hz
    ((r1_full_charge_of_original_repeat_zero D S hB hs hz hq hr).trans hs.symm) f

theorem r1_full_charge_degree_patch_identity
    (hz : D.centralDeep.card=1) (hfull : Fintype.card (Charge D S)=8) :
    D.rootDegree+Fintype.card (PatchFace D S)=8 := by
  have hc:=charge_card D S
  have hf:=Fintype.card_congr (faceSplit D S)
  simp only [Fintype.card_sum] at hf
  have hd:=r1_rootDegree_eq_star D S hz
  omega

/-- These five arithmetic alternatives describe original root faces.
They neither enumerate realizations nor assert a regular eight-wheel.
-/
theorem r1_full_charge_face_counts
    (hz : D.centralDeep.card=1) (hfull : Fintype.card (Charge D S)=8) :
    (D.rootDegree=4 ∧ Fintype.card (NormalFace D S)=0 ∧
      Fintype.card (PatchFace D S)=4) ∨
    (D.rootDegree=5 ∧ Fintype.card (NormalFace D S)=2 ∧
      Fintype.card (PatchFace D S)=3) ∨
    (D.rootDegree=6 ∧ Fintype.card (NormalFace D S)=4 ∧
      Fintype.card (PatchFace D S)=2) ∨
    (D.rootDegree=7 ∧ Fintype.card (NormalFace D S)=6 ∧
      Fintype.card (PatchFace D S)=1) ∨
    (D.rootDegree=8 ∧ Fintype.card (NormalFace D S)=8 ∧
      Fintype.card (PatchFace D S)=0) := by
  have hc:=charge_card D S
  have hd:=r1_full_charge_degree_patch_identity D S hz hfull
  have hlow:=normal_patch_four D S
  omega

theorem r1_repeat_zero_face_counts
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hz : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (hr : D.centralAngularCycle.repeatedOwners.card=0) :
    (D.rootDegree=4 ∧ Fintype.card (NormalFace D S)=0 ∧
      Fintype.card (PatchFace D S)=4) ∨
    (D.rootDegree=5 ∧ Fintype.card (NormalFace D S)=2 ∧
      Fintype.card (PatchFace D S)=3) ∨
    (D.rootDegree=6 ∧ Fintype.card (NormalFace D S)=4 ∧
      Fintype.card (PatchFace D S)=2) ∨
    (D.rootDegree=7 ∧ Fintype.card (NormalFace D S)=6 ∧
      Fintype.card (PatchFace D S)=1) ∨
    (D.rootDegree=8 ∧ Fintype.card (NormalFace D S)=8 ∧
      Fintype.card (PatchFace D S)=0) :=
  r1_full_charge_face_counts D S hz
    (r1_full_charge_of_original_repeat_zero D S hB hs hz hq hr)

private theorem no_selected_repeat_injective (hz : ShellNeighbors D S)
    (hr : (selectedRepeatedOwners D S hz).card=0) :
    Function.Injective (chargeOwner D S hz) := by
  intro c d he
  by_contra hcd
  let o:=chargeOwner D S hz c
  have hc : c∈selectedFiber D S hz o:=(mem_selectedFiber D S hz o c).mpr rfl
  have hd : d∈selectedFiber D S hz o:=(mem_selectedFiber D S hz o d).mpr he.symm
  have hsub : ({c,d} : Finset (Charge D S))⊆selectedFiber D S hz o := by
    intro q hq
    rcases Finset.mem_insert.mp hq with h|h
    · exact h.symm ▸ hc
    · exact (Finset.mem_singleton.mp h).symm ▸ hd
  have hcard:=Finset.card_le_card hsub
  rw [Finset.card_pair hcd] at hcard
  have hm : o∈selectedRepeatedOwners D S hz:=
    (mem_selectedRepeatedOwners D S hz o).mpr hcard
  rw [Finset.card_eq_zero.mp hr] at hm
  exact Finset.notMem_empty _ hm

/-- If the original rim repeats once, every actual origin-star selection
also repeats once. A zero-repeat selection would fill all eight rim edges,
and hence make the original complete supporter map injective. -/
theorem r1_selected_repeat_one_of_original_repeat_one
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hz : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (hr : D.centralAngularCycle.repeatedOwners.card=1) :
    (selectedRepeatedOwners D S (single_deep_shell_neighbors D S hz)).card=1 := by
  let hsn:=single_deep_shell_neighbors D S hz
  have hle:=b14_selected_repeat_count_le_one D S hB hs hq hsn
  by_contra hn
  have hzero : (selectedRepeatedOwners D S hsn).card=0 := by omega
  have hinj:=no_selected_repeat_injective D S hsn hzero
  have hfull:=r1_selected_full D S hB hs hz hinj
  have he:=full_repeatedOwners_card D S hs hsn hfull
  rw [hr,hzero] at he
  omega

theorem b14_selected_repeat_deficit_le_gap
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hq : D.outsideCentral.card=0) (hz : ShellNeighbors D S) :
    selectedRepeatDeficit D S hz≤(gapCap : ℝ) := by
  have h:=Finset.sum_le_sum (s:=selectedRepeatedOwners D S hz)
    (fun o _=>sub_le_self (gapCap : ℝ) (D.physical_arc o).1)
  have hc : ((selectedRepeatedOwners D S hz).card : ℝ)≤1 := by
    exact_mod_cast b14_selected_repeat_count_le_one D S hB hs hq hz
  have hh:=mul_le_mul_of_nonneg_right hc (show (0 : ℝ)≤(gapCap : ℝ) by norm_num [gapCap])
  simp only [Finset.sum_const,nsmul_eq_mul,one_mul] at h hh
  exact h.trans hh

/-- The old coarse price now excludes every original R1 star with at
most five charges. The exact worst-case budget is 983271466517/10^12.
This consumes the new one-repeat bound; it is not another unused resource.
-/
theorem r1_charge_count_ge_six
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hz : D.centralDeep.card=1) (hq : D.outsideCentral.card=0) :
    6≤Fintype.card (Charge D S) := by
  let hsn:=single_deep_shell_neighbors D S hz
  have h:=grouped_coarse_budget D S hsn
  have hd:=b14_selected_repeat_deficit_le_gap D S hB hs hq hsn
  have he:=charge_card D S
  by_contra hn
  have hc : (Fintype.card (NormalFace D S) : ℝ)+
      2*(Fintype.card (PatchFace D S) : ℝ)≤5 := by
    exact_mod_cast (show Fintype.card (NormalFace D S)+
      2*Fintype.card (PatchFace D S)≤5 by omega)
  have hp : (0 : ℝ)≤(Fintype.card (PatchFace D S) : ℝ):=by positivity
  rw [hB] at h
  norm_num [-Fintype.card_subtype_compl,DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3,
    DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3,DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3,gapCap] at h hd
  nlinarith only [h,hd,hc,hp]

/-- Current honest actual R1 parent reduction. The complete distinct
support branch and the unique original zero-fan branch remain explicit.
No charge completeness is asserted in the latter branch.
-/
theorem r1_support_residual
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hz : D.centralDeep.card=1) (hq : D.outsideCentral.card=0) :
    (D.centralAngularCycle.repeatedOwners.card=0 ∧
      Function.Injective D.supportOwner ∧
      (∀i,0<D.fanLength i) ∧ Fintype.card (Charge D S)=8 ∧
      Function.Bijective (chargeEdge D S (single_deep_shell_neighbors D S hz)) ∧
      (∀f : PatchFace D S,ShortPatch D S (single_deep_shell_neighbors D S hz) f) ∧
      D.rootDegree+Fintype.card (PatchFace D S)=8) ∨
    (D.centralAngularCycle.repeatedOwners.card=1 ∧
      (selectedRepeatedOwners D S (single_deep_shell_neighbors D S hz)).card=1 ∧
      6≤Fintype.card (Charge D S) ∧ Fintype.card (Charge D S)≤8 ∧
      ∃ z : Fin D.centralBoundary.size,
        D.fanLength z=0 ∧ (∀i,D.fanLength i=0 → i=z) ∧
          D.centralAngularCycle.repeatedOwners={D.centralSupportSlot z}) := by
  have hrle:=D.b14_repeated_support_count_le_one hB hs hq
  by_cases hr : D.centralAngularCycle.repeatedOwners.card=0
  · exact Or.inl ⟨hr,D.b14_support_injective_of_repeat_zero hB hq hr,
      D.b14_all_fans_positive_of_repeat_zero hq hr,
      r1_full_charge_of_original_repeat_zero D S hB hs hz hq hr,
      r1_repeat_zero_chargeEdge_bijective D S hB hs hz hq hr,
      r1_repeat_zero_all_patches_short D S hB hs hz hq hr,
      r1_full_charge_degree_patch_identity D S hz
        (r1_full_charge_of_original_repeat_zero D S hB hs hz hq hr)⟩
  · have hr1 : D.centralAngularCycle.repeatedOwners.card=1 := by omega
    have hc:=charge_count D S (single_deep_shell_neighbors D S hz)
    rw [hs] at hc
    have hc8 : Fintype.card (Charge D S)≤8 := by
      rw [charge_card D S]
      exact hc
    exact Or.inr ⟨hr1,r1_selected_repeat_one_of_original_repeat_one D S hB hs hz hq hr1,
      r1_charge_count_ge_six D S hB hs hz hq,hc8,
      D.b14_single_repeat_unique_zero hB hs hq hr1⟩

end OriginEarStar

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover

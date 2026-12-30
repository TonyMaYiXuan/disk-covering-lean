module

public import DiskCovering.N23.Lower.Classification.B15SingleZeroRimExclusion
public import DiskCovering.N23.Lower.Classification.B15PositiveCapsNN
public import DiskCovering.N23.Lower.Classification.B15ZeroRepeatFullCharge

@[expose] public section

/-! Every actual B15 collar has injective rim supporters. The original
fan-position injection is already proved for every physical cap case,
independently of root degree. It converts each repeated support fiber
into an actual zero fan, preserving the original used-owner slot.

Two zero fans are impossible by the signed seven-rim budget. One
repeated owner is impossible by the collapsed six-owner budget. These
two actual consumers remove all repetition before the complete-charge
theorem is used. No cap, fan, full-charge or no-repeat premise is added.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

/-- A repeated slot of the original complete rim supplies a real zero
fan with precisely that slot. No selected-charge surjectivity is used.
-/
theorem b15_repeated_slot_zero_exists (hB : D.B=15)
    (o : Fin D.centralAngularCycle.K)
    (ho : o∈D.centralAngularCycle.repeatedOwners) :
    ∃ i : Fin D.centralBoundary.size,
      D.fanLength i=0 ∧ D.centralSupportSlot i=o := by
  have hq := (D.fifteen_owner_central_counts hB).2.2
  have hm : 2≤(D.centralAngularCycle.supportFiber o).card :=
    (Finset.mem_filter.mp ho).2
  obtain ⟨i,hi,j,hj,hne⟩ := Finset.one_lt_card.mp (show
      1<(D.centralAngularCycle.supportFiber o).card by omega)
  have hiowner : D.supportOwner i=D.centralAngularCycle.usedOwner o := by
    have hh := (D.centralAngularCycle.mem_supportFiber i o).mp hi
    exact (D.centralAngularCycle_support i).symm.trans hh
  have hjowner : D.supportOwner j=D.centralAngularCycle.usedOwner o := by
    have hh := (D.centralAngularCycle.mem_supportFiber j o).mp hj
    exact (D.centralAngularCycle_support j).symm.trans hh
  rcases D.support_collision_zero_of_injective hq
    (D.b15_fanPosition_injective hB hq) hne (hiowner.trans hjowner.symm) with h | h
  · refine ⟨j,h.2.symm ▸ h.1,?_⟩
    apply D.centralAngularCycle.usedOwner_injective
    exact (D.centralSupportSlot_spec j).trans hjowner
  · refine ⟨i,h.2.symm ▸ h.1,?_⟩
    apply D.centralAngularCycle.usedOwner_injective
    exact (D.centralSupportSlot_spec i).trans hiowner

/-- Distinct original repeated-owner slots give distinct actual zero
fans. This reverses the existing zero-to-repeated injection without
using a Normal-only star or assuming a complete wheel.
-/
theorem b15_repeated_support_count_le_zero_fans (hB : D.B=15) :
    D.centralAngularCycle.repeatedOwners.card≤D.zeroFans.card := by
  let f : {o // o∈D.centralAngularCycle.repeatedOwners}→{i // i∈D.zeroFans} :=
    fun o=>⟨Classical.choose (D.b15_repeated_slot_zero_exists hB o.val o.property),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Classical.choose_spec (D.b15_repeated_slot_zero_exists hB o.val o.property)).1⟩⟩
  have hslot (o : {o // o∈D.centralAngularCycle.repeatedOwners}) :
      D.centralSupportSlot (f o).val=o.val :=
    (Classical.choose_spec (D.b15_repeated_slot_zero_exists hB o.val o.property)).2
  have hinj : Function.Injective f := by
    intro o p he
    apply Subtype.ext
    have hh := congrArg (fun i : {i // i∈D.zeroFans}=>D.centralSupportSlot i.val) he
    simpa only [hslot] using hh
  have hc := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_coe] using hc

theorem b15_repeated_support_count_le_one (hB : D.B=15) :
    D.centralAngularCycle.repeatedOwners.card≤1 :=
  (D.b15_repeated_support_count_le_zero_fans hB).trans (D.b15_zero_fan_count_le_one hB)

/-- All original repeated supporters are excluded, for every actual
cap count and every origin-star degree in the fifteen-owner class.
-/
theorem b15_repeated_support_count_zero (hB : D.B=15) :
    D.centralAngularCycle.repeatedOwners.card=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro o ho
  have hpos := Finset.card_pos.mpr ⟨o,ho⟩
  have hle := D.b15_repeated_support_count_le_one hB
  have hr : D.centralAngularCycle.repeatedOwners.card=1 := by omega
  obtain ⟨i,hi,_⟩ := D.b15_repeated_slot_zero_exists hB o ho
  exact D.b15_one_repeat_zero_fan_impossible hB hr i hi

theorem b15_all_fans_positive (hB : D.B=15)
    (i : Fin D.centralBoundary.size) : 0<D.fanLength i := by
  apply Nat.pos_of_ne_zero
  intro hi
  have hq := (D.fifteen_owner_central_counts hB).2.2
  have ho := D.zero_support_repeated hq i hi
  have he := Finset.card_eq_zero.mp (D.b15_repeated_support_count_zero hB)
  rw [he] at ho
  exact Finset.notMem_empty _ ho

theorem b15_support_injective (hB : D.B=15) :
    Function.Injective D.supportOwner := by
  have hq := (D.fifteen_owner_central_counts hB).2.2
  intro i j he
  exact D.support_equal_after_positive_fans_of_injective hq
    (D.b15_fanPosition_injective hB hq) i j
    (D.b15_all_fans_positive hB _) (D.b15_all_fans_positive hB _) he

namespace OriginEarStar
variable (S : OriginStar D)

theorem b15_selected_repeat_count_zero (hB : D.B=15) (hz : ShellNeighbors D S) :
    (selectedRepeatedOwners D S hz).card=0 := by
  have hinj : Function.Injective (chargeOwner D S hz) :=
    (D.b15_support_injective hB).comp (chargeEdge_injective D S hz)
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro o ho
  have htwo := (mem_selectedRepeatedOwners D S hz o).mp ho
  have hone : (selectedFiber D S hz o).card≤1 := by
    apply Finset.card_le_one.mpr
    intro c hc d hd
    exact hinj (((mem_selectedFiber D S hz o c).mp hc).trans
      ((mem_selectedFiber D S hz o d).mp hd).symm)
  change 2≤(selectedFiber D S hz o).card at htwo
  omega

/-- Selected support owners have no repeats (`b15_selected_repeat_count_zero`),
so full charge is obtained for every B15 original star without extra hypotheses.
-/
theorem b15_full_charge (hB : D.B=15) :
    Fintype.card (Charge D S)=D.centralShell.card := by
  let hz := single_deep_shell_neighbors D S (D.fifteen_owner_central_counts hB).2.1
  exact b15_zero_repeat_full_charge D S hB hz (b15_selected_repeat_count_zero D S hB hz)

theorem b15_charge_card (hB : D.B=15) : Fintype.card (Charge D S)=7 :=
  (b15_full_charge D S hB).trans (D.fifteen_owner_central_counts hB).1

theorem b15_chargeEdge_bijective (hB : D.B=15) (hz : ShellNeighbors D S) :
    Function.Bijective (chargeEdge D S hz) :=
  b15_zero_repeat_chargeEdge_bijective D S hB hz (b15_selected_repeat_count_zero D S hB hz)

theorem b15_all_patches_short (hB : D.B=15) (hz : ShellNeighbors D S)
    (f : PatchFace D S) : ShortPatch D S hz f :=
  b15_zero_repeat_all_patches_short D S hB hz (b15_selected_repeat_count_zero D S hB hz) f

theorem b15_degree_patch_identity (hB : D.B=15) :
    D.rootDegree+Fintype.card (PatchFace D S)=7 := by
  let hz := single_deep_shell_neighbors D S (D.fifteen_owner_central_counts hB).2.1
  exact b15_zero_repeat_degree_patch_identity D S hB hz
    (b15_selected_repeat_count_zero D S hB hz)

theorem b15_full_charge_face_counts (hB : D.B=15) :
    (D.rootDegree=4 ∧ Fintype.card (NormalFace D S)=1 ∧
      Fintype.card (PatchFace D S)=3) ∨
    (D.rootDegree=5 ∧ Fintype.card (NormalFace D S)=3 ∧
      Fintype.card (PatchFace D S)=2) ∨
    (D.rootDegree=6 ∧ Fintype.card (NormalFace D S)=5 ∧
      Fintype.card (PatchFace D S)=1) ∨
    (D.rootDegree=7 ∧ Fintype.card (NormalFace D S)=7 ∧
      Fintype.card (PatchFace D S)=0) := by
  let hz := single_deep_shell_neighbors D S (D.fifteen_owner_central_counts hB).2.1
  exact b15_zero_repeat_face_counts D S hB hz (b15_selected_repeat_count_zero D S hB hz)

end OriginEarStar

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover

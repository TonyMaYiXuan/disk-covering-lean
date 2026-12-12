module

public import DiskCovering.N27.Lower.Classification.Bundle05

@[expose] public section

/-! Distinct original outer sectors share at most one owner. A single
monotone lift partitions [0,B]. The only extra identification after
reduction modulo B is 0=B; two intervals could share two distinct residues
only if their lengths add to B. Actual lengths are at most B-12, so that
alternative is impossible for B=16,17. All endpoints and zero widths are
retained. No unproved disjointness or canonical-frame premise is assumed. -/
namespace DiskCovering.N27.Lower.Classification.SectorInterval

open DiskCovering.N27.Lower.Classification.SupportRunOrder

def Member (m a b x : ℕ) : Prop := (a ≤ x ∧ x ≤ b) ∨ (x=0 ∧ b=m)

theorem modular_member {m a b x : ℕ} (hab : a ≤ b) (hbm : b ≤ m)
    (_hgap : b-a < m) (hxm : x < m) :
    (if a%m ≤ x then x-a%m else m+x-a%m) ≤ b-a ↔ Member m a b x := by
  by_cases ha : a=m
  · have hb : b=m := by omega
    simp only [ha,hb,Nat.mod_self,Nat.zero_le,ite_true,Nat.sub_zero,Nat.sub_self,Member]
    constructor <;> intro hx
    · right; exact ⟨by omega, trivial⟩
    · rcases hx with ⟨h1, _⟩ | ⟨rfl, _⟩ <;> omega
  · have ham : a < m := by omega
    rw [Nat.mod_eq_of_lt ham]
    unfold Member
    split_ifs <;> omega

theorem common_unique {m a b c d x y : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hdm : d ≤ m)
    (hxm : x < m) (hym : y < m) (hshort : (b-a)+(d-c) < m)
    (hx0 : Member m a b x) (hx1 : Member m c d x)
    (hy0 : Member m a b y) (hy1 : Member m c d y) : x=y := by
  rcases hx0 with hx0 | hx0 <;> rcases hx1 with hx1 | hx1 <;>
    rcases hy0 with hy0 | hy0 <;> rcases hy1 with hy1 | hy1 <;> omega

theorem closed_arc_right {m : ℕ} (a b x : Fin m) :
    DiskCovering.N27.Lower.Classification.ShellArcData.position a x ≤ DiskCovering.N27.Lower.Classification.ShellArcData.position a b ↔
      DiskCovering.N27.Lower.Classification.ShellArcData.position x b ≤ DiskCovering.N27.Lower.Classification.ShellArcData.position a b := by
  rw [position_relative a x b]
  have hx := position_lt a x
  have hb := position_lt a b
  split_ifs <;> omega

theorem position_left_injective {m : ℕ} (base : Fin m) :
    Function.Injective (DiskCovering.N27.Lower.Classification.ShellArcData.position base) := by
  intro a b he
  have h := position_relative base a b
  rw [he,ite_eq_left (le_refl _),Nat.sub_self] at h
  exact (position_zero_iff a b).mp h

theorem position_right_injective {m : ℕ} (base : Fin m) :
    Function.Injective (fun a => DiskCovering.N27.Lower.Classification.ShellArcData.position a base) := by
  intro a b he
  dsimp only at he
  have h := position_reflected base a b
  rw [he,ite_eq_left (le_refl _),Nat.sub_self] at h
  exact ((position_zero_iff b a).mp h).symm

end DiskCovering.N27.Lower.Classification.SectorInterval

namespace DiskCovering.N27.Lower.Classification.ActualSectorDisjoint

open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N27.Lower.Classification.SupportRunOrder DiskCovering.N27.Lower.Classification.ActualOuterArc DiskCovering.N27.Lower.Classification.ActualShellOuterLink DiskCovering.N27.Lower.Classification.ActualSectorFilling
open scoped Classical
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)
local instance : NeZero D.size := ⟨by have := D.size_ge_three; omega⟩
variable (L : ActualSupportLift C D)

def ownerCoordinate (o : Fin C.ownerCycle.count) : ℕ :=
  if L.reverse then DiskCovering.N27.Lower.Classification.ShellArcData.position o (C.supportCycleIndex D 0)
    else DiskCovering.N27.Lower.Classification.ShellArcData.position (C.supportCycleIndex D 0) o

theorem ownerCoordinate_lt (o : Fin C.ownerCycle.count) :
    ownerCoordinate C D L o < C.ownerCycle.count := by
  cases hr : L.reverse <;>
    simp only [ownerCoordinate,hr,Bool.false_eq_true,ite_false,ite_true] <;> exact position_lt _ _

theorem ownerCoordinate_injective : Function.Injective (ownerCoordinate C D L) := by
  intro a b he
  cases hr : L.reverse <;>
    simp only [ownerCoordinate, hr, Bool.false_eq_true, ite_false, ite_true] at he
  · exact DiskCovering.N27.Lower.Classification.SectorInterval.position_left_injective (C.supportCycleIndex D 0) he
  · exact DiskCovering.N27.Lower.Classification.SectorInterval.position_right_injective (C.supportCycleIndex D 0) he

theorem arc_to_interval (j : Fin D.size) (o : Fin C.ownerCycle.count)
    (ho : DiskCovering.N27.Lower.Classification.ShellArcData.position (start C D L j) o ≤ width C D L j) :
    DiskCovering.N27.Lower.Classification.SectorInterval.Member C.ownerCycle.count
      (L.value (previous D j).castSucc) (L.value (previous D j).succ)
      (ownerCoordinate C D L o) := by
  let i := previous D j
  have hwithin : (if L.reverse then DiskCovering.N27.Lower.Classification.ShellArcData.position o (C.supportCycleIndex D i)
      else DiskCovering.N27.Lower.Classification.ShellArcData.position (C.supportCycleIndex D i) o) ≤ width C D L j := by
    cases hr : L.reverse
    · simpa only [start,sectorStart,hr,Bool.false_eq_true,ite_false] using ho
    · have h' : DiskCovering.N27.Lower.Classification.ShellArcData.position (start C D L j) o ≤
          DiskCovering.N27.Lower.Classification.ShellArcData.position (start C D L j) (finish C D L j) := by
        rw [←width_eq]
        exact ho
      have hh := (DiskCovering.N27.Lower.Classification.SectorInterval.closed_arc_right (start C D L j) (finish C D L j) o).mp h'
      rw [←width_eq] at hh
      simpa only [finish,sectorEnd,hr,ite_true] using hh
  have hformula : (if L.reverse then DiskCovering.N27.Lower.Classification.ShellArcData.position o (C.supportCycleIndex D i)
      else DiskCovering.N27.Lower.Classification.ShellArcData.position (C.supportCycleIndex D i) o) =
      if orientedCoordinate (C.supportCycleIndex D) L.reverse i ≤ ownerCoordinate C D L o
      then ownerCoordinate C D L o-orientedCoordinate (C.supportCycleIndex D) L.reverse i
      else C.ownerCycle.count+ownerCoordinate C D L o-
        orientedCoordinate (C.supportCycleIndex D) L.reverse i := by
    cases hr : L.reverse
    · simpa only [hr,Bool.false_eq_true,ite_false,orientedCoordinate,coordinate,ownerCoordinate] using
        position_relative (C.supportCycleIndex D 0) (C.supportCycleIndex D i) o
    · simpa only [hr,ite_true,orientedCoordinate,ownerCoordinate] using
        position_reflected (C.supportCycleIndex D 0) (C.supportCycleIndex D i) o
  rw [hformula,←L.residue i] at hwithin
  exact (DiskCovering.N27.Lower.Classification.SectorInterval.modular_member (L.step_monotone i) (L.value_le_period i.succ)
    (width_lt C D L j) (ownerCoordinate_lt C D L o)).mp hwithin

theorem widths_pair_short (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (j k : Fin D.size) : width C D L j+width C D L k < C.ownerCycle.count := by
  have hB : C.ownerCycle.count=16 ∨ C.ownerCycle.count=17 := by
    rw [C.ownerCycle_count]
    rcases hp with h | h | h | h <;> omega
  have hj := DiskCovering.N27.Lower.Classification.SupportWordBounds.single_step C D hB L (previous D j)
  have hk := DiskCovering.N27.Lower.Classification.SupportWordBounds.single_step C D hB L (previous D k)
  change width C D L j ≤ C.ownerCycle.count-12 at hj
  change width C D L k ≤ C.ownerCycle.count-12 at hk
  rcases hB with hB | hB <;> omega

theorem common_owner_index_unique
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (j k : Fin D.size) (hjk : j ≠ k) (u v : Fin C.ownerCycle.count)
    (hju : DiskCovering.N27.Lower.Classification.ShellArcData.position (start C D L j) u ≤ width C D L j)
    (hku : DiskCovering.N27.Lower.Classification.ShellArcData.position (start C D L k) u ≤ width C D L k)
    (hjv : DiskCovering.N27.Lower.Classification.ShellArcData.position (start C D L j) v ≤ width C D L j)
    (hkv : DiskCovering.N27.Lower.Classification.ShellArcData.position (start C D L k) v ≤ width C D L k) : u=v := by
  let i := previous D j
  let l := previous D k
  have hil : i ≠ l := (finRotate D.size).symm.injective.ne hjk
  have hju' := arc_to_interval C D L j u hju
  have hku' := arc_to_interval C D L k u hku
  have hjv' := arc_to_interval C D L j v hjv
  have hkv' := arc_to_interval C D L k v hkv
  apply ownerCoordinate_injective C D L
  by_cases hi : i.val < l.val
  · have hcross := L.monotone (show i.succ ≤ l.castSucc by
      change i.val+1 ≤ l.val
      omega)
    exact DiskCovering.N27.Lower.Classification.SectorInterval.common_unique (L.step_monotone i) hcross (L.step_monotone l)
      (L.value_le_period l.succ) (ownerCoordinate_lt C D L u) (ownerCoordinate_lt C D L v)
      (widths_pair_short C D L hp j k) hju' hku' hjv' hkv'
  · have hli : l.val < i.val := by
      have hne : i.val ≠ l.val := fun he => hil (Fin.ext he)
      omega
    have hcross := L.monotone (show l.succ ≤ i.castSucc by
      change l.val+1 ≤ i.val
      omega)
    exact DiskCovering.N27.Lower.Classification.SectorInterval.common_unique (L.step_monotone l) hcross (L.step_monotone i)
      (L.value_le_period i.succ) (ownerCoordinate_lt C D L u) (ownerCoordinate_lt C D L v)
      (widths_pair_short C D L hp k j) hku' hju' hkv' hjv'

theorem owner_arc_common_unique
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (j k : Fin D.size) (hjk : j ≠ k) {a b : Fin C.siteCount}
    (haj : a ∈ ownerArc C D L j) (hak : a ∈ ownerArc C D L k)
    (hbj : b ∈ ownerArc C D L j) (hbk : b ∈ ownerArc C D L k) : a=b := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp haj
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hbj
  exact congrArg C.ownerCycle.owner (common_owner_index_unique C D L hp j k hjk u v
    (Finset.mem_filter.mp hu).2 ((mem_ownerArc C D L k u).mp hak)
    (Finset.mem_filter.mp hv).2 ((mem_ownerArc C D L k v).mp hbk))

theorem owner_arc_inter_card
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (j k : Fin D.size) (hjk : j ≠ k) :
    (ownerArc C D L j ∩ ownerArc C D L k).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  exact owner_arc_common_unique C D L hp j k hjk
    (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp ha).2
    (Finset.mem_inter.mp hb).1 (Finset.mem_inter.mp hb).2





end
end DiskCovering.N27.Lower.Classification.ActualSectorDisjoint

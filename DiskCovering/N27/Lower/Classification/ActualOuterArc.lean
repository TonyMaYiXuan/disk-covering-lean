module

public import DiskCovering.N27.Lower.Classification.ActualShellOuterLink
public import DiskCovering.N27.Lower.Classification.SupportWordBounds

@[expose] public section

/-! Every actual owner neighbor of a shell vertex lies on its one closed
owner interval. The interval uses exactly the global support lift and its
single reflection. This is a consequence of the actual F₂ cut equations;
it is not an assumed compatible outer order. -/
namespace DiskCovering.N27.Lower.Classification.ActualOuterArc
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open DiskCovering.N27.Lower.Classification.AnnularCutFilling DiskCovering.N27.Lower.Classification.SupportRunOrder DiskCovering.N27.Lower.Classification.SupportAccounting DiskCovering.N27.Lower.Classification.ActualShellOuterLink
open scoped Classical
noncomputable section

theorem position_previous {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    DiskCovering.N27.Lower.Classification.ShellArcData.position j ((finRotate n).symm j) = n-1 := by
  let p := (finRotate n).symm j
  have he : (p.val+1)%n = j.val := by
    simpa only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] using
      congrArg Fin.val ((finRotate n).apply_symm_apply j)
  have hp := p.isLt
  have hj := j.isLt
  change DiskCovering.N27.Lower.Classification.ShellArcData.position j p = n-1
  rw [position_linear]
  by_cases h : p.val+1 < n
  · rw [Nat.mod_eq_of_lt h] at he
    rw [ite_eq_right (by omega)]
    omega
  · have hh : p.val+1 = n := by omega
    rw [hh,Nat.mod_self] at he
    rw [ite_eq_left (by omega)]
    omega

/-- At either end of a nonempty proper shell arc, its two incident rim
edges are on different sides, including the cyclic seam. -/
theorem endpoint_edges_separated {n : ℕ} (hn : 3 ≤ n)
    (a b j : Fin n) (hab : a ≠ b) (hj : j = a ∨ j = b) :
    ¬(DiskCovering.N27.Lower.Classification.ShellArcData.position a j < DiskCovering.N27.Lower.Classification.ShellArcData.position a b ↔
      DiskCovering.N27.Lower.Classification.ShellArcData.position a ((finRotate n).symm j) < DiskCovering.N27.Lower.Classification.ShellArcData.position a b) := by
  have hpos : 0 < DiskCovering.N27.Lower.Classification.ShellArcData.position a b := by
    have hh := position_zero_iff a b
    omega
  have hlt := position_lt a b
  rcases hj with rfl | hjb
  · rw [position_self,position_previous (by omega : 2 ≤ n)]
    omega
  · rw [hjb]
    have hba : 0 < DiskCovering.N27.Lower.Classification.ShellArcData.position b a := by
      have hh := position_zero_iff b a
      have hne := hab.symm
      omega
    have hban := position_lt b a
    have hprev := position_previous (by omega : 2 ≤ n) b
    rw [position_relative b a b,position_self,
      ite_eq_right (by omega),position_relative b a ((finRotate n).symm b),hprev,
      ite_eq_left (by omega)]
    omega

/-- A point distinct from both endpoints of a complementary closed arc
lies in the strict complementary arc. -/
theorem strict_complement {m : ℕ} (left right v : Fin m)
    (hbound : DiskCovering.N27.Lower.Classification.ShellArcData.position right v ≤ m-DiskCovering.N27.Lower.Classification.ShellArcData.position left right)
    (hleft : v ≠ left) (hright : v ≠ right) :
    DiskCovering.N27.Lower.Classification.ShellArcData.position left right < DiskCovering.N27.Lower.Classification.ShellArcData.position left v := by
  have hv : 0 < DiskCovering.N27.Lower.Classification.ShellArcData.position left v := by
    have hh := position_zero_iff left v
    have hn := hleft.symm
    omega
  have hrv : 0 < DiskCovering.N27.Lower.Classification.ShellArcData.position right v := by
    have hh := position_zero_iff right v
    have hn := hright.symm
    omega
  have hlr := position_lt left right
  rw [position_relative left right v] at hbound hrv
  split_ifs at hbound hrv <;> omega

theorem third_value {n m : ℕ} (s : Fin n → Fin m)
    (hcard : 3 ≤ (used s).card) (a b : Fin m) :
    ∃ j, s j ≠ a ∧ s j ≠ b := by
  by_contra h
  have hs : used s ⊆ {a,b} := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    have hj : s j = a ∨ s j = b := by
      by_contra hn
      exact h ⟨j,by tauto⟩
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hj
  have hh := Finset.card_le_card hs
  have hp : ({a,b} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
  omega

variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)
local instance : NeZero D.size := ⟨by have := D.size_ge_three; omega⟩

theorem used_ge_six (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size) :
    6 ≤ (used (C.supportCycleIndex D)).card := by
  have hh := DiskCovering.N27.Lower.Classification.SupportPatternBounds.actual_cycle_counts C D hp
  unfold DiskCovering.N27.Lower.Classification.SupportPatternBounds.Allowed at hh
  split_ifs at hh <;> omega

theorem owner_walk_avoids_label (a b v : Fin C.ownerCycle.count)
    (havoid : DiskCovering.N27.Lower.Classification.ShellArcData.position a b < DiskCovering.N27.Lower.Classification.ShellArcData.position a v) :
    C.ownerCycle.owner v ∉
      (ownerWalk C a (DiskCovering.N27.Lower.Classification.ShellArcData.position a b)).support := by
  intro hv
  obtain ⟨t,ht,he⟩ := ownerWalk_support C a (DiskCovering.N27.Lower.Classification.ShellArcData.position a b) _ hv
  have htN : t < C.ownerCycle.count := lt_of_le_of_lt ht (position_lt a b)
  have hlabel : v = DiskCovering.N27.Lower.Classification.ShellArcData.point a t := C.ownerCycle.owner_injective he
  have hp : DiskCovering.N27.Lower.Classification.ShellArcData.position a (DiskCovering.N27.Lower.Classification.ShellArcData.point a t) = t :=
    owner_position_point C a ⟨t,htN⟩
  rw [←hlabel] at hp
  omega

/-- A true owner arc connecting two shell vertices must meet at least
one of the two support owners at either shell endpoint. These support
owners remain single physical labels when they are equal. -/
theorem endpoint_arc_cannot_avoid (hdeep : deepSites C.centers ⊆ C.block)
    (a b j : Fin D.size) (hab : a ≠ b) (hj : j = a ∨ j = b)
    (x y : Fin C.ownerCycle.count)
    (hx : VoronoiAdjacent C.centers (D.vertex a) (C.ownerCycle.owner x))
    (hy : VoronoiAdjacent C.centers (D.vertex b) (C.ownerCycle.owner y))
    (hleft : DiskCovering.N27.Lower.Classification.ShellArcData.position x y <
      DiskCovering.N27.Lower.Classification.ShellArcData.position x (C.supportCycleIndex D (previous D j)))
    (hright : DiskCovering.N27.Lower.Classification.ShellArcData.position x y <
      DiskCovering.N27.Lower.Classification.ShellArcData.position x (C.supportCycleIndex D j)) : False := by
  let length := DiskCovering.N27.Lower.Classification.ShellArcData.endpoint a b
  let p := ownerWalk C x (DiskCovering.N27.Lower.Classification.ShellArcData.position x y)
  have hend : DiskCovering.N27.Lower.Classification.ShellArcData.point a length.val = b :=
    DiskCovering.N27.Lower.Classification.ShellArcData.endpoint_point (DiskCovering.N27.Lower.Classification.ShellChordFilling.shell_size_le_twelve C D)
      D.size_ge_three a b
  have hx' : VoronoiAdjacent C.centers (DiskCovering.N27.Lower.Classification.ShellChordFilling.site D a 0)
      (ownerPoint C x 0) := by
    simpa only [DiskCovering.N27.Lower.Classification.ShellChordFilling.site,ownerPoint,DiskCovering.N27.Lower.Classification.ShellArcData.point_zero] using hx
  have hy' : VoronoiAdjacent C.centers (DiskCovering.N27.Lower.Classification.ShellChordFilling.site D a length.val)
      (ownerPoint C x (DiskCovering.N27.Lower.Classification.ShellArcData.position x y)) := by
    simpa only [DiskCovering.N27.Lower.Classification.ShellChordFilling.site,ownerPoint,hend,owner_point_position] using hy
  have hL : D.support (previous D j) ∉ p.support := by
    rw [←C.supportCycleIndex_label D (previous D j)]
    exact owner_walk_avoids_label C x y _ hleft
  have hR : D.support j ∉ p.support := by
    rw [←C.supportCycleIndex_label D j]
    exact owner_walk_avoids_label C x y _ hright
  have hs := avoided_supports_on_same_side C D hdeep a length p
    (ownerWalk_owners C _ _) hx' hy' j (previous D j) hR hL
  exact endpoint_edges_separated D.size_ge_three a b j hab hj hs

def sectorStart (L : ActualSupportLift C D) (j : Fin D.size) : Fin C.ownerCycle.count :=
  if L.reverse then C.supportCycleIndex D j
  else C.supportCycleIndex D (previous D j)

def sectorEnd (L : ActualSupportLift C D) (j : Fin D.size) : Fin C.ownerCycle.count :=
  if L.reverse then C.supportCycleIndex D (previous D j)
  else C.supportCycleIndex D j

theorem sector_length (L : ActualSupportLift C D) (j : Fin D.size) :
    DiskCovering.N27.Lower.Classification.ShellArcData.position (sectorStart C D L j) (sectorEnd C D L j) =
      L.increment (previous D j) := by
  have hh := L.increment_position (actual_support_nonconstant C D) (previous D j)
  cases hr : L.reverse <;>
    simpa only [sectorStart,sectorEnd,hr,Bool.false_eq_true,ite_true,ite_false,next_previous] using hh

theorem supports_in_complement (L : ActualSupportLift C D) (j a : Fin D.size) :
    DiskCovering.N27.Lower.Classification.ShellArcData.position (sectorEnd C D L j) (C.supportCycleIndex D a) ≤
      C.ownerCycle.count-L.increment (previous D j) := by
  have hh := L.complement_arc_bound (previous D j) a
  cases hr : L.reverse <;>
    simpa only [sectorEnd,hr,Bool.false_eq_true,ite_true,ite_false,next_previous] using hh

/-- Closed owner interval for EVERY original owner neighbor. The endpoint
labels are unchanged, and the reflection is precisely L.reverse. No
selected face table, compatible outer order, or attachment-free link is
assumed in this implication. -/
theorem owner_neighbor_in_closed_arc
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (hdeep : deepSites C.centers ⊆ C.block) (L : ActualSupportLift C D)
    (j : Fin D.size) (o : Fin C.ownerCycle.count)
    (ho : VoronoiAdjacent C.centers (D.vertex j) (C.ownerCycle.owner o)) :
    DiskCovering.N27.Lower.Classification.ShellArcData.position (sectorStart C D L j) o ≤ L.increment (previous D j) := by
  by_contra hbad
  let left := sectorStart C D L j
  let right := sectorEnd C D L j
  have hlen : DiskCovering.N27.Lower.Classification.ShellArcData.position left right = L.increment (previous D j) :=
    sector_length C D L j
  have ho' : DiskCovering.N27.Lower.Classification.ShellArcData.position left right < DiskCovering.N27.Lower.Classification.ShellArcData.position left o := by
    have hlt : L.increment (previous D j) < DiskCovering.N27.Lower.Classification.ShellArcData.position left o := by
      simpa only [left] using lt_of_not_ge hbad
    simpa only [hlen] using hlt
  obtain ⟨a,haL,haR⟩ := third_value (C.supportCycleIndex D)
    (by have := used_ge_six C D hp; omega) left right
  have ha : DiskCovering.N27.Lower.Classification.ShellArcData.position left right <
      DiskCovering.N27.Lower.Classification.ShellArcData.position left (C.supportCycleIndex D a) := by
    apply strict_complement left right _ _ haL haR
    rw [hlen]
    exact supports_in_complement C D L j a
  have haj : a ≠ j := by
    intro he
    subst a
    cases hr : L.reverse
    · exact haR (by simp only [right,sectorEnd,hr,Bool.false_eq_true,ite_false])
    · exact haL (by simp only [left,sectorStart,hr,ite_true])
  have haAdj : VoronoiAdjacent C.centers (D.vertex a)
      (C.ownerCycle.owner (C.supportCycleIndex D a)) := by
    rw [C.supportCycleIndex_label]
    exact (C.central_support_left_adj D a).symm
  have avoid (x y : Fin C.ownerCycle.count)
      (hx : DiskCovering.N27.Lower.Classification.ShellArcData.position left right < DiskCovering.N27.Lower.Classification.ShellArcData.position left x)
      (hy : DiskCovering.N27.Lower.Classification.ShellArcData.position left x ≤ DiskCovering.N27.Lower.Classification.ShellArcData.position left y) :
      DiskCovering.N27.Lower.Classification.ShellArcData.position x y < DiskCovering.N27.Lower.Classification.ShellArcData.position x left ∧
      DiskCovering.N27.Lower.Classification.ShellArcData.position x y < DiskCovering.N27.Lower.Classification.ShellArcData.position x right := by
    exact ⟨relative_base_outside left x y (by omega) hy,
      relative_outside left x y right (by omega) hy (Or.inl hx)⟩
  by_cases horder : DiskCovering.N27.Lower.Classification.ShellArcData.position left o ≤
      DiskCovering.N27.Lower.Classification.ShellArcData.position left (C.supportCycleIndex D a)
  · have hav := avoid o (C.supportCycleIndex D a) ho' horder
    apply endpoint_arc_cannot_avoid C D hdeep j a j haj.symm (Or.inl rfl)
      o (C.supportCycleIndex D a) ho haAdj
    · cases hr : L.reverse
      · simpa only [left,sectorStart,hr,Bool.false_eq_true,ite_false] using hav.1
      · simpa only [right,sectorEnd,hr,ite_true] using hav.2
    · cases hr : L.reverse
      · simpa only [right,sectorEnd,hr,Bool.false_eq_true,ite_false] using hav.2
      · simpa only [left,sectorStart,hr,ite_true] using hav.1
  · have hav := avoid (C.supportCycleIndex D a) o ha (by omega)
    apply endpoint_arc_cannot_avoid C D hdeep a j j haj (Or.inr rfl)
      (C.supportCycleIndex D a) o haAdj ho
    · cases hr : L.reverse
      · simpa only [left,sectorStart,hr,Bool.false_eq_true,ite_false] using hav.1
      · simpa only [right,sectorEnd,hr,ite_true] using hav.2
    · cases hr : L.reverse
      · simpa only [right,sectorEnd,hr,Bool.false_eq_true,ite_false] using hav.2
      · simpa only [left,sectorStart,hr,ite_true] using hav.1





end
end DiskCovering.N27.Lower.Classification.ActualOuterArc

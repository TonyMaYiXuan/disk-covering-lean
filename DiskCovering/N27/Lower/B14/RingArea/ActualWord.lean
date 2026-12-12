module

public import DiskCovering.N27.Lower.Classification.SupportWordBounds
public import DiskCovering.N27.Lower.Classification.Bundle06
public import DiskCovering.N27.Lower.Classification.ActualShellOuterLink
public import DiskCovering.N27.Lower.Classification.Bundle00

@[expose] public section

namespace DiskCovering.N27.Lower.B14.RingArea.Classification.Area14
open DiskCovering.N27.Lower.Classification (ActualCompetitor)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N27.Lower.Classification.SupportRunOrder
open scoped BigOperators

noncomputable section

variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)
local instance : NeZero D.size := ⟨by have := D.size_ge_three; omega⟩

/-- A genuine directed support increment cannot jump the long way around
fourteen owners, because every original support would then lie in the
same closed complementary arc of at most two steps. -/
theorem increment_le_two (hB : C.ownerCycle.count = 14)
    (L : ActualSupportLift C D) (i : Fin D.size) :
    L.increment i ≤ 2 := by
  have hnonconstant := actual_support_nonconstant C D
  have hp := L.increment_position hnonconstant i
  have hs := C.supportCycleIndex_neighbor_span D i
  rw [← C.ownerCycle_count] at hs
  have hspan : min (L.increment i) (C.ownerCycle.count-L.increment i) ≤
      C.ownerCycle.count-12 := by
    cases hr : L.reverse
    · have he : DiskCovering.N27.Lower.Classification.ShellArcData.position (C.supportCycleIndex D i)
          (C.supportCycleIndex D (finRotate D.size i)) = L.increment i := by
        simpa [hr] using hp
      simpa only [DiskCovering.N27.Lower.Classification.SupportWordBounds.span_eq_position,he] using hs
    · have he : DiskCovering.N27.Lower.Classification.ShellArcData.position (C.supportCycleIndex D (finRotate D.size i))
          (C.supportCycleIndex D i) = L.increment i := by
        simpa [hr] using hp
      rw [DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan_comm] at hs
      simpa only [DiskCovering.N27.Lower.Classification.SupportWordBounds.span_eq_position,he] using hs
  by_contra hbad
  have hcomplement : C.ownerCycle.count-L.increment i ≤ 5 := by
    omega
  cases hr : L.reverse
  · apply DiskCovering.N27.Lower.Classification.SupportOwnerArc.not_in_five_gap_arc C D
      (C.supportCycleIndex D (finRotate D.size i))
    intro j
    have hj := L.complement_arc_bound i j
    simp only [hr,Bool.false_eq_true,ite_false] at hj
    exact hj.trans hcomplement
  · apply DiskCovering.N27.Lower.Classification.SupportOwnerArc.not_in_five_gap_arc C D (C.supportCycleIndex D i)
    intro j
    have hj := L.complement_arc_bound i j
    simp only [hr,ite_true] at hj
    exact hj.trans hcomplement

theorem actual_word_exists (hB : C.owners.card = 14) :
    ∃ L : ActualSupportLift C D, (∀ i, L.increment i ≤ 2) ∧
      (∑ i : Fin D.size, L.increment i) = 14 := by
  obtain ⟨L⟩ := actual_support_lift C D C.all_deep_in_block
  have count : C.ownerCycle.count = 14 := C.ownerCycle_count.trans hB
  exact ⟨L, increment_le_two C D count L, L.increment_sum.trans count⟩

end
end DiskCovering.N27.Lower.B14.RingArea.Classification.Area14

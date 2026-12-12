module

public import DiskCovering.N27.Lower.Classification.SupportRunOrder
public import DiskCovering.N27.Lower.Classification.SupportWindowGap
public import DiskCovering.N27.Lower.Classification.SupportPatternBounds

@[expose] public section

/-! From the arbitrary real cover to the COMPLETE necessary support-word
constraints. All steps come from one cyclic lift, with one reflection flag.
The long alternative of a short undirected owner span is excluded by the
actual closed complementary five-gap arc, not silently discarded. -/
namespace DiskCovering.N27.Lower.Classification.SupportWordBounds

open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.N27.Lower.Classification.SupportRunOrder DiskCovering.N27.Lower.Classification.SupportAccounting Residual.SourcePathDomain
open scoped BigOperators
noncomputable section

theorem span_eq_position {B : ℕ} (a b : Fin B) :
    DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan a b =
      min (DiskCovering.N27.Lower.Classification.ShellArcData.position a b) (B-DiskCovering.N27.Lower.Classification.ShellArcData.position a b) := by
  have ha := a.isLt
  have hb := b.isLt
  rw [DiskCovering.N27.Lower.Classification.SupportOwnerArc.position_eq]
  dsimp only [DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan]
  split_ifs <;> omega

variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)

local instance : NeZero D.size := ⟨by have := D.size_ge_three; omega⟩

/-- The missing direction choice in an undirected short-span bound is
resolved on the whole actual support family. A forbidden long jump would
put every support in its complementary closed five-gap arc. -/
theorem single_step (hB : C.ownerCycle.count = 16 ∨ C.ownerCycle.count = 17)
    (L : ActualSupportLift C D) (i : Fin D.size) :
    L.increment i ≤ C.ownerCycle.count-12 := by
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
      simpa only [span_eq_position,he] using hs
    · have he : DiskCovering.N27.Lower.Classification.ShellArcData.position (C.supportCycleIndex D (finRotate D.size i))
          (C.supportCycleIndex D i) = L.increment i := by
        simpa [hr] using hp
      rw [DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan_comm] at hs
      simpa only [span_eq_position,he] using hs
  by_contra hbad
  have hcomplement : C.ownerCycle.count-L.increment i ≤ 5 := by
    rcases hB with hB|hB <;> omega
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

theorem steps_eq_increment (L : ActualSupportLift C D) (i : Fin D.size) :
    (if L.reverse then
      Residual.SourcePathDomain.Cyclic.steps (C.supportCycleIndex D (finRotate D.size i)) (C.supportCycleIndex D i)
    else Residual.SourcePathDomain.Cyclic.steps (C.supportCycleIndex D i) (C.supportCycleIndex D (finRotate D.size i))) =
      L.increment i := by
  simpa only [DiskCovering.N27.Lower.Classification.SupportWindowGap.steps_eq_position] using
    L.increment_position (actual_support_nonconstant C D) i

/-- The common OII witness for the middle edge supplies all six actual
endpoints. Reversing the one global orientation only reverses this triple. -/
theorem adjacent_steps (hB : C.ownerCycle.count = 16 ∨ C.ownerCycle.count = 17)
    (L : ActualSupportLift C D) (i : Fin D.size) :
    L.increment i+L.increment (finRotate D.size i) ≤ C.ownerCycle.count-10 := by
  let j := finRotate D.size i
  let owners : Fin 3 → Fin C.ownerCycle.count :=
    if L.reverse then ![C.supportCycleIndex D (finRotate D.size j),
      C.supportCycleIndex D j,C.supportCycleIndex D i]
    else ![C.supportCycleIndex D i,C.supportCycleIndex D j,
      C.supportCycleIndex D (finRotate D.size j)]
  let pick : Fin 3 → Fin 3 := if L.reverse then ![2,1,0] else id
  have howners (t : Fin 3) : owners t =
      C.supportCycleIndex D (C.supportWindowEdge D j (pick t)) := by
    cases hr : L.reverse <;> fin_cases t <;>
      simp [owners,pick,j,DiskCovering.N27.Lower.Classification.ActualCompetitor.supportWindowEdge,hr]
  obtain ⟨phi,lifted,hcap⟩ := C.supportWindow_common_cap D j
  have hcommon : ∃ phi : ℝ, ∃ lifted : (Fin 3 × Fin 2) → ℝ, ∀ v,
      DiskCovering.Geometry.Wheel.RelativeBoundaryAngle.unitPoint (lifted v) = C.ownerEndpoint (owners v.1) v.2 ∧
        phi-6/5 ≤ lifted v ∧ lifted v ≤ phi+6/5 := by
    refine ⟨phi,(fun v => lifted (pick v.1,v.2)),?_⟩
    intro v
    rw [howners]
    exact hcap (pick v.1,v.2)
  have hi := steps_eq_increment C D L i
  have hj := steps_eq_increment C D L j
  have hbi := single_step C D hB L i
  have hbj := single_step C D hB L j
  have hleft : Residual.SourcePathDomain.Cyclic.steps (owners 0) (owners 1) ≤ C.ownerCycle.count-12 := by
    cases hr : L.reverse
    · have he : Residual.SourcePathDomain.Cyclic.steps (C.supportCycleIndex D i)
          (C.supportCycleIndex D j) = L.increment i := by
        simpa only [hr,Bool.false_eq_true,ite_false] using hi
      simp only [owners,hr,Bool.false_eq_true,ite_false]
      change Residual.SourcePathDomain.Cyclic.steps (C.supportCycleIndex D i) (C.supportCycleIndex D j) ≤ _
      rw [he]
      exact hbi
    · have he : Residual.SourcePathDomain.Cyclic.steps (C.supportCycleIndex D (finRotate D.size j))
          (C.supportCycleIndex D j) = L.increment j := by
        simpa only [hr,ite_eq_left (rfl : (true : Bool)=true),ite_true] using hj
      simp only [owners,hr,ite_true]
      change Residual.SourcePathDomain.Cyclic.steps (C.supportCycleIndex D (finRotate D.size j))
        (C.supportCycleIndex D j) ≤ _
      rw [he]
      exact hbj
  have hright : Residual.SourcePathDomain.Cyclic.steps (owners 1) (owners 2) ≤ C.ownerCycle.count-12 := by
    cases hr : L.reverse
    · have he : Residual.SourcePathDomain.Cyclic.steps (C.supportCycleIndex D j)
          (C.supportCycleIndex D (finRotate D.size j)) = L.increment j := by
        simpa only [hr,Bool.false_eq_true,ite_false] using hj
      simp only [owners,hr,Bool.false_eq_true,ite_false]
      change Residual.SourcePathDomain.Cyclic.steps (C.supportCycleIndex D j)
        (C.supportCycleIndex D (finRotate D.size j)) ≤ _
      rw [he]
      exact hbj
    · have he : Residual.SourcePathDomain.Cyclic.steps (C.supportCycleIndex D j)
          (C.supportCycleIndex D i) = L.increment i := by
        simpa only [hr,ite_eq_left (rfl : (true : Bool)=true),ite_true] using hi
      simp only [owners,hr,ite_true]
      change Residual.SourcePathDomain.Cyclic.steps (C.supportCycleIndex D j) (C.supportCycleIndex D i) ≤ _
      rw [he]
      exact hbi
  have hb := DiskCovering.N27.Lower.Classification.SupportWindowGap.pair_step_bound C hB owners hcommon hleft hright
  cases hr : L.reverse
  · simp only [owners,hr,Bool.false_eq_true,ite_false] at hb
    change Residual.SourcePathDomain.Cyclic.steps (C.supportCycleIndex D i) (C.supportCycleIndex D j)+
      Residual.SourcePathDomain.Cyclic.steps (C.supportCycleIndex D j)
        (C.supportCycleIndex D (finRotate D.size j)) ≤ _ at hb
    simp only [hr,Bool.false_eq_true,ite_false] at hi hj
    rw [hi,hj] at hb
    exact hb
  · simp only [owners,hr,ite_true] at hb
    change Residual.SourcePathDomain.Cyclic.steps (C.supportCycleIndex D (finRotate D.size j))
        (C.supportCycleIndex D j)+
      Residual.SourcePathDomain.Cyclic.steps (C.supportCycleIndex D j) (C.supportCycleIndex D i) ≤ _ at hb
    simp only [hr,ite_true] at hi hj
    rw [hj,hi] at hb
    simpa only [Nat.add_comm] using hb

/-- These are consequences of the cover, not extra fields on an actual
competitor or a strengthened replacement of one of the four parent goals. -/
theorem actual_word_constraints (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (hdeep : deepSites C.centers ⊆ C.block) :
    ∃ L : ActualSupportLift C D,
      (∑ i : Fin D.size, L.increment i) = C.ownerCycle.count ∧
      (∀ i, L.increment i ≤ C.ownerCycle.count-12) ∧
      (∀ i, L.increment i+L.increment (finRotate D.size i) ≤ C.ownerCycle.count-10) ∧
      DiskCovering.N27.Lower.Classification.SupportPatternBounds.Allowed C.owners.card D.size
        (used (C.supportCycleIndex D)).card (repeated (C.supportCycleIndex D)).card := by
  have hB : C.ownerCycle.count = 16 ∨ C.ownerCycle.count = 17 := by
    rw [C.ownerCycle_count]
    rcases hp with h|h|h|h <;> omega
  obtain ⟨L⟩ := actual_support_lift C D hdeep
  exact ⟨L,L.increment_sum,single_step C D hB L,adjacent_steps C D hB L,
    DiskCovering.N27.Lower.Classification.SupportPatternBounds.actual_cycle_counts C D hp⟩




end
end DiskCovering.N27.Lower.Classification.SupportWordBounds

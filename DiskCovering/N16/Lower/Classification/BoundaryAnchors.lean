module

public import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.N16.Lower.Classification.Angles
public import DiskCovering.N16.Lower.Classification.Model

@[expose] public section

/-! The actual cyclic owner contacts, rotated to start at a tie, provide
the boundary anchors consumed by the small-cycle interface. -/

namespace DiskCovering.N16.Classification

open DiskCovering.N16.Root

noncomputable section

def CyclicBoundaryOwnerWalk.anchorTurn
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin (model.ownerEntrySequence.length + 1)) : ℝ :=
  if h : i.val < model.ownerEntrySequence.length then
    model.normalizedEntryTurn ⟨i.val, h⟩ else 1

def CyclicBoundaryOwnerWalk.anchorOwner
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin model.ownerEntrySequence.length) : Point :=
  model.boundaryCycleSite (model.nextEntryIndex i)

theorem CyclicBoundaryOwnerWalk.anchorTurn_gap_pos
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (i : Fin model.ownerEntrySequence.length) :
    0 < model.anchorTurn ⟨i.val + 1, by omega⟩ -
      model.anchorTurn ⟨i.val, by omega⟩ := by
  have hB := model.ownerEntrySequence_length_ge_eleven
  by_cases hnext : i.val + 1 < model.ownerEntrySequence.length
  · have hlt : (⟨i.val, i.isLt⟩ : Fin model.ownerEntrySequence.length) <
        ⟨i.val + 1, hnext⟩ := by
      apply Fin.lt_def.mpr
      change i.val < i.val + 1
      omega
    have hm := model.normalizedEntryTurn_strictMono hlt
    simpa [anchorTurn, hnext, i.isLt] using sub_pos.mpr hm
  · have hi : i = ⟨model.ownerEntrySequence.length - 1, by omega⟩ := by
      apply Fin.ext
      change i.val = model.ownerEntrySequence.length - 1
      have := i.isLt
      omega
    have hm := model.normalizedEntryTurn_wrap_gap_pos hnoBoundary
    have hend : model.anchorTurn ⟨i.val + 1, by omega⟩ = 1 := by
      simp [anchorTurn, hnext]
    have hstart : model.anchorTurn ⟨i.val, by omega⟩ = model.normalizedEntryTurn i := by
      simp [anchorTurn, i.isLt]
    rw [hend, hstart, hi]
    exact hm

theorem CyclicBoundaryOwnerWalk.anchorTurn_gap_le_cap
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (i : Fin model.ownerEntrySequence.length) :
    model.anchorTurn ⟨i.val + 1, by omega⟩ -
      model.anchorTurn ⟨i.val, by omega⟩ ≤ (Classification.Input.gapCapTurns : ℝ) := by
  have hB := model.ownerEntrySequence_length_ge_eleven
  have hcap : (boundaryArcTurns : ℝ) = (Classification.Input.gapCapTurns : ℝ) := by
    norm_num [boundaryArcTurns, Classification.Input.gapCapTurns]
  by_cases hnext : i.val + 1 < model.ownerEntrySequence.length
  · have hm := model.normalizedEntryTurn_adjacent_gap_lt_cap hnoBoundary
        ⟨i.val, by omega⟩
    rw [hcap] at hm
    simpa [anchorTurn, hnext, i.isLt] using hm.le
  · have hi : i = ⟨model.ownerEntrySequence.length - 1, by omega⟩ := by
      apply Fin.ext
      change i.val = model.ownerEntrySequence.length - 1
      have := i.isLt
      omega
    have hm := model.normalizedEntryTurn_wrap_gap_lt_cap hnoBoundary
    rw [hcap] at hm
    have hend : model.anchorTurn ⟨i.val + 1, by omega⟩ = 1 := by
      simp [anchorTurn, hnext]
    have hstart : model.anchorTurn ⟨i.val, by omega⟩ = model.normalizedEntryTurn i := by
      simp [anchorTurn, i.isLt]
    rw [hend, hstart, hi]
    exact hm.le

theorem CyclicBoundaryOwnerWalk.anchorPoint_right
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin model.ownerEntrySequence.length) :
    Classification.Model.circlePoint (2 * Real.pi *
        model.anchorTurn ⟨i.val + 1, by omega⟩) =
      boundaryPoint (model.normalizedEntryTurn (model.nextEntryIndex i)) := by
  have hB := model.ownerEntrySequence_length_ge_eleven
  by_cases hnext : i.val + 1 < model.ownerEntrySequence.length
  · have hindex : model.nextEntryIndex i = ⟨i.val + 1, hnext⟩ := by
      apply Fin.ext
      simp [CyclicBoundaryOwnerWalk.nextEntryIndex, Nat.mod_eq_of_lt hnext]
    rw [hindex]
    simp [anchorTurn, hnext, Classification.Model.circlePoint, boundaryPoint, DiskCovering.UnitDiskVoronoi.boundaryPoint]
  · have hlast : i.val + 1 = model.ownerEntrySequence.length := by
      have := i.isLt
      omega
    have hindex : model.nextEntryIndex i = ⟨0, by omega⟩ := by
      apply Fin.ext
      simp [CyclicBoundaryOwnerWalk.nextEntryIndex, hlast]
    rw [hindex, model.normalizedEntryTurn_first_zero]
    calc
      Classification.Model.circlePoint (2 * Real.pi * model.anchorTurn ⟨i.val + 1, by omega⟩) =
          boundaryPoint 1 := by
            simp [anchorTurn, hnext, Classification.Model.circlePoint, boundaryPoint, DiskCovering.UnitDiskVoronoi.boundaryPoint]
      _ = boundaryPoint 0 := by simpa using boundaryPoint_period_one 0

/-- Exact physical anchors and radius rods from the real boundary-owner
walk; the owner assigned to an interval is the site after its first tie. -/
def CyclicBoundaryOwnerWalk.boundaryAnchors
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k)) :
    Classification.Model.BoundaryAnchors model.ownerEntrySequence.length
      model.anchorOwner r := by
  have hB := model.ownerEntrySequence_length_ge_eleven
  have hpi : 0 < 2 * Real.pi := by positivity
  refine
    { angle := fun i => 2 * Real.pi * model.anchorTurn i
      first := ?_
      last := ?_
      gap_pos := ?_
      gap_cap := ?_
      left_rod := ?_
      right_rod := ?_ }
  · have hseqne : model.ownerEntrySequence ≠ [] := by
      intro heq
      simp [heq] at hB
    simp [anchorTurn, model.normalizedEntryTurn_first_zero, hseqne]
  · simp [anchorTurn]
  · intro i
    have h := mul_pos hpi (model.anchorTurn_gap_pos hnoBoundary i)
    nlinarith
  · intro i
    have h := mul_le_mul_of_nonneg_left (model.anchorTurn_gap_le_cap hnoBoundary i) hpi.le
    nlinarith
  · intro i
    have h := (model.normalizedEntryTurn_boundaryCycle_rods_le_radius hnoBoundary i).2
    simpa [anchorOwner, anchorTurn, i.isLt, Classification.Model.circlePoint, boundaryPoint, DiskCovering.UnitDiskVoronoi.boundaryPoint] using h
  · intro i
    rw [model.anchorPoint_right i]
    exact (model.normalizedEntryTurn_boundaryCycle_rods_le_radius
      hnoBoundary (model.nextEntryIndex i)).1

theorem CyclicBoundaryOwnerWalk.actual_boundary_anchors
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k)) :
    Nonempty (Classification.Model.BoundaryAnchors model.ownerEntrySequence.length
      model.anchorOwner r) :=
  ⟨model.boundaryAnchors hnoBoundary⟩

end
end DiskCovering.N16.Classification

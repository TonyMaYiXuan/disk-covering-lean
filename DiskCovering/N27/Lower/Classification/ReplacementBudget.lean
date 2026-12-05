module

public import DiskCovering.N27.Lower.Classification.Competitor
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-!
# Actual deletion and replacement budgets

The minimum-cardinality competitor gives a counting bound once the retained
and added disks cover the cells of the deleted sites at its original radius.
-/

namespace DiskCovering.N27.Classification.ActualCompetitor

noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

def retainedLabels (deleted : Finset (Fin C.siteCount)) : Finset (Fin C.siteCount) :=
  Finset.univ \ deleted

def replacementCenters (deleted : Finset (Fin C.siteCount)) {k : ℕ}
    (added : Fin k → Point) : Fin ((C.retainedLabels deleted).card + k) → Point :=
  Fin.addCases (restrictCenters C.centers (C.retainedLabels deleted)) added

private theorem retained_distance {deleted : Finset (Fin C.siteCount)}
    {k : ℕ} (added : Fin k → Point) {i : Fin C.siteCount} (hi : i ∉ deleted)
    {p : Point} (hp : sqDist p (C.centers i) ≤ C.coveringRadius ^ 2) :
    ∃ j, sqDist p (C.replacementCenters deleted added j) ≤ C.coveringRadius ^ 2 := by
  classical
  have hmem : i ∈ C.retainedLabels deleted := by
    simp only [retainedLabels, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact hi
  let j := (C.retainedLabels deleted).equivFin ⟨i, hmem⟩
  refine ⟨Fin.castAdd k j, ?_⟩
  simpa [replacementCenters, restrictCenters, j] using hp

/-- Repair is stated only on actual nearest cells of the deleted labels.
The other cells keep their original serving center.  All occurrences of a
retained or added center therefore refer to a single physical point. -/
theorem replacement_covers_of_cells (deleted : Finset (Fin C.siteCount))
    {k : ℕ} (added : Fin k → Point)
    (hrepair : ∀ i ∈ deleted, ∀ p, VoronoiCell C.centers i p →
      (∃ j, j ∉ deleted ∧ sqDist p (C.centers j) ≤ C.coveringRadius ^ 2) ∨
      (∃ j, sqDist p (added j) ≤ C.coveringRadius ^ 2)) :
    covers ((C.retainedLabels deleted).card + k)
      (C.replacementCenters deleted added) C.coveringRadius := by
  classical
  let _ : NeZero C.siteCount := ⟨ne_of_gt C.prepared.positive⟩
  refine ⟨C.radius_nonneg, ?_⟩
  intro p hp
  obtain ⟨i, hi⟩ := closest_cell_exists C.centers p hp
  by_cases hid : i ∈ deleted
  · rcases hrepair i hid p hi with hret | hadd
    · obtain ⟨j, hj, hd⟩ := hret
      exact C.retained_distance added hj hd
    · obtain ⟨j, hj⟩ := hadd
      refine ⟨Fin.natAdd (C.retainedLabels deleted).card j, ?_⟩
      simpa only [replacementCenters, Fin.addCases_right] using hj
  · exact C.retained_distance added hid (cell_distance_le C.covers_actual hi)

/-- The radius ceiling and global minimum are consumed here, after the
replacement has been constructed as a genuine cover of the whole disk. -/
theorem deleted_card_le_added (deleted : Finset (Fin C.siteCount))
    {k : ℕ} (added : Fin k → Point)
    (hrepair : ∀ i ∈ deleted, ∀ p, VoronoiCell C.centers i p →
      (∃ j, j ∉ deleted ∧ sqDist p (C.centers j) ≤ C.coveringRadius ^ 2) ∨
      (∃ j, sqDist p (added j) ≤ C.coveringRadius ^ 2)) :
    deleted.card ≤ k := by
  classical
  have hcover := C.replacement_covers_of_cells deleted added hrepair
  have hmin : C.siteCount ≤ (C.retainedLabels deleted).card + k :=
    C.minimum_disks hcover C.below_candidate
  have hcard : (C.retainedLabels deleted).card + deleted.card = C.siteCount := by
    simpa [retainedLabels] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ deleted)
  omega

/-- Outside the region retained centers keep responsibility. Inside the
region they can share responsibility with one new center. -/
theorem deleted_card_le_one_of_region (deleted : Finset (Fin C.siteCount))
    (region : Set Point) (newCenter : Point)
    (hscreen : ∀ i ∈ deleted, ∀ p, VoronoiCell C.centers i p → p ∉ region →
      ∃ j, j ∉ deleted ∧ sqDist p (C.centers j) ≤ C.coveringRadius ^ 2)
    (hfill : ∀ p ∈ region, inUnitDisk p →
      (∃ j, j ∉ deleted ∧ sqDist p (C.centers j) ≤ C.coveringRadius ^ 2) ∨
      sqDist p newCenter ≤ C.coveringRadius ^ 2) : deleted.card ≤ 1 := by
  apply C.deleted_card_le_added deleted (fun _ : Fin 1 => newCenter)
  intro i hi p hp
  by_cases hregion : p ∈ region
  · rcases hfill p hregion hp.1 with hret | hnew
    · exact Or.inl hret
    · exact Or.inr ⟨0, hnew⟩
  · exact Or.inl (hscreen i hi p hp hregion)
end
end DiskCovering.N27.Classification.ActualCompetitor

module

public import DiskCovering.N29.Lower.Classification.AutonomousBlock
public import DiskCovering.N29.Lower.Classification.CountWindow
public import DiskCovering.N29.Lower.Classification.FewDisks
public import DiskCovering.N29.Lower.Classification.OriginalRimBoundary
public import DiskCovering.N29.Configuration

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open scoped Classical

/-- The original minimum, face set, marked rim, and autonomous block used by
every branch of the lower bound. -/
structure Mother {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) : Prop where
  least : CappedMinimum 29 n r d
  marks : ∀ i ∈ positiveOwners d, StrictAt d i (mark i)
  window : CountWindow d r
  filling : FilledLabels D.labels
  disk : ∃ a : Orientation D.labels, GeometricDisk d a
  boundary : frontier (polygonDomain d D.labels.2) = rimTrace d D.labels.2
  autonomous : Autonomous d mark r D.labels Q
  rank : 28 ≤ n
  coarse : 10/49 ≤ r
  strict : r < radius
  cap : r < (Root.cap : ℝ)

theorem Mother.of_diagram {n : ℕ} {r : ℝ} {d : Fin n → Point}
    (h : CappedMinimum 29 n r d) (hcounts : CountWindow d r) {mark : Fin n → Rim}
    (hmark : ∀ i ∈ positiveOwners d, StrictAt d i (mark i)) (D : PhysicalDiagram d mark r)
    (hroot : r < radius) (hcap : r < (Root.cap : ℝ)) : ∃ Q, Mother D Q := by
  have hfill := D.incidences.recurs.filled_labels (by have := hcounts.positive_min; omega)
  have hu : r < 2/9 := hcap.trans (by norm_num [Root.cap])
  obtain ⟨Q, hQ⟩ := D.incidences.recurs.autonomous h.covering hu
  obtain ⟨a, disk⟩ := D.incidences.recurs.geometric_disk h
  exact ⟨Q, h, hmark, hcounts, hfill, ⟨a, disk⟩, D.incidences.recurs.rim_frontier h a disk,
    hQ, at_least_28 h.covering hcap.le, radius_10_49 h.covering h.count_le, hroot, hcap⟩

theorem Mother.block_budget {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} (M : Mother D Q) :
    Q.card + (positiveOwners d).card ≤ n := by
  have h := M.autonomous.attachment_budget.1
  omega

theorem Mother.all_nonowners {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} (M : Mother D Q)
    (full : Q.card + (positiveOwners d).card = n) : Q = Finset.univ \ positiveOwners d := by
  apply Finset.eq_of_subset_of_card_le
  · intro j hj
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp M.autonomous.nonowners hj⟩
  · have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (positiveOwners d))
    simp only [Finset.card_univ, Fintype.card_fin] at h
    omega

end DiskCovering.N29.Lower.Classification

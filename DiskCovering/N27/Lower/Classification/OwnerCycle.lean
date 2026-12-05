module

public import DiskCovering.N27.Lower.Classification.Competitor

@[expose] public section

namespace DiskCovering.N27.Classification.ActualCompetitor

open UnitDiskVoronoi TwoLayerBoundaryCount
open scoped BigOperators

noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

def ownerCycle : RadialBoundaryCycle.BoundaryCycle C.centers :=
  C.prepared.boundaryCycle C.radius_lt_half

theorem ownerCycle_count : C.ownerCycle.count = C.owners.card :=
  C.ownerCycle.count_eq_boundary_card

theorem ownerCycle_exact (i : Fin C.siteCount) :
    i ∈ C.owners ↔ ∃ k, C.ownerCycle.owner k = i :=
  C.ownerCycle.owner_range i

def responsibilityAngle (i : Fin C.ownerCycle.count) : ℝ :=
  2 * C.ownerCycle.halfArc i

theorem responsibilityAngle_pos (i : Fin C.ownerCycle.count) :
    0 < C.responsibilityAngle i := by
  exact mul_pos (by norm_num) (C.ownerCycle.halfArc_pos i)

theorem responsibilityAngle_sum :
    (∑ i : Fin C.ownerCycle.count, C.responsibilityAngle i) = 2 * Real.pi := by
  simp only [responsibilityAngle, ← Finset.mul_sum, C.ownerCycle.halfArc_sum]

theorem responsibilityAngle_le (i : Fin C.ownerCycle.count) :
    C.responsibilityAngle i ≤ 2 * Real.arcsin C.coveringRadius := by
  exact mul_le_mul_of_nonneg_left
    (C.ownerCycle.halfArc_le_arcsin C.prepared.normalizedCover C.radius_lt_half i)
    (by norm_num)

theorem responsibility_arc_rods (i : Fin C.ownerCycle.count) (u : ℝ)
    (hu : u ∈ Set.Icc (C.ownerCycle.turns i.castSucc) (C.ownerCycle.turns i.succ)) :
    sqDist (boundaryPoint u) (C.centers (C.ownerCycle.owner i)) ≤
      C.coveringRadius ^ 2 :=
  cell_distance_le C.prepared.cover (C.ownerCycle.owns_arc i u hu)

theorem owner_far {i : Fin C.siteCount} (hi : i ∈ C.owners) :
    1 - C.coveringRadius ≤ length (C.centers i) :=
  boundary_center_far C.prepared.cover hi


end
end DiskCovering.N27.Classification.ActualCompetitor

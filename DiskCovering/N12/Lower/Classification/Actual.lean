module

public import DiskCovering.N12.Lower.Classification.ActualData
public import DiskCovering.N12.Root.Thresholds

@[expose] public section

/-! The exact scalar specialization of geometric preparation.  In particular,
the continuous angles supplied below belong to the *whole* certificate
domain and the six counts arise from an arbitrary strict competitor. -/

namespace DiskCovering.N12.Lower.Classification
open Root (angleCap radius radius_full_arc_cap' radius_lt_four_elevenths radius_positive radius_sq_lt_squaredThreshold squaredThreshold)

abbrev ActualCompetitor := Classification.ActualCoverData radius (angleCap : ℝ)

theorem strict_cover_actualCompetitor {c : Fin 12 → Point} {r : ℝ}
    (hc : covers 12 c r) (hr : r < radius) :
    ∃ D : ActualCompetitor, r < D.ρ :=
  Classification.strict_cover_actualData hc hr radius_lt_four_elevenths.le
    radius_full_arc_cap'

theorem actualCompetitor_radius_sq_lt (D : ActualCompetitor) : D.ρ ^ 2 < radius ^ 2 := by
  have hn := D.radius_nonneg
  have hlt := D.below_target
  have hp := radius_positive
  nlinarith

theorem actualCompetitor_below_threshold (D : ActualCompetitor) :
    D.ρ ^ 2 < (squaredThreshold : ℝ) :=
  (actualCompetitor_radius_sq_lt D).trans radius_sq_lt_squaredThreshold

/-- This reduction is intentionally conditional on the continuous lower
bound.  It isolates precisely the theorem the complete topology/energy
pipeline must supply; a finite-data check alone does not discharge it. -/
theorem lower_bound_of_actual_energy
    (henergy : ∀ D : ActualCompetitor, radius ^ 2 ≤ D.ρ ^ 2) :
    ∀ r : ℝ, feasible 12 r → radius ≤ r := by
  intro r hr
  by_contra hn
  obtain ⟨c, hc⟩ := hr
  obtain ⟨D, _⟩ := strict_cover_actualCompetitor hc (lt_of_not_ge hn)
  exact (not_le_of_gt (actualCompetitor_radius_sq_lt D)) (henergy D)

end DiskCovering.N12.Lower.Classification

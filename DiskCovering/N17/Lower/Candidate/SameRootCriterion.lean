module

public import DiskCovering.N17.Lower.Candidate.Isolation
public import DiskCovering.N17.Root.RecoveryKKT
public import DiskCovering.N17.Root.RecoveryBox
public import DiskCovering.N17.Root.Isolation

@[expose] public section

/-! Bind the original 82-coordinate local exclusion to the same actual root.
The competitor is arbitrary apart from the explicit rod, unit and phase-box
conditions; no symmetry of the competitor is assumed. -/

namespace DiskCovering.N17.Lower.Candidate
open Root (RootSpec exactRoot radius)

open scoped BigOperators
open DiskCovering.N17.Lower.Candidate.IsolationForm

theorem recovered_kkt_work {z : Fin 81 → ℝ} (hz : RootSpec z) :
    KKTWork (Root.recovered z) := by
  intro q hq0
  have h0 : q 0 = (1, 0) := by
    simpa [Root.OriginalData.node] using hq0
  simpa [weight, weightIndex, mu, muIndex, anchor] using
    Root.recovered_work hz q h0

/-- The actual candidate is isolated in the final phase box once the
finite 82-dimensional check is supplied. -/
theorem exactRoot_isolated_in_final_box_of_check
    (hcheck : IsolationCriterion.check = true)
    (q : Fin 42 → Point) (hq0 : q 0 = (1, 0))
    (hrods : ∀ e, sqDist (q (Root.OriginalData.edges e).1)
      (q (Root.OriginalData.edges e).2) ≤ Root.recovered exactRoot 82)
    (u : Fin 11 → ℝ) (hu : Localization.PhaseBox u)
    (hanchors : ∀ a, q (anchor a) = Geometry.Circle.CirclePhaseBall.point (u a)) :
    q = Root.OriginalData.node (Root.recovered exactRoot) := by
  have hz := Root.exactRoot_specification
  apply isolate_in_final_box hcheck (Root.recovered exactRoot) (Root.recovered_box hz)
    (Root.recovered_rods hz) ?_ (recovered_kkt_work hz) q ?_ hrods u hu hanchors
  · intro a
    simpa [anchor, Root.OriginalData.anchors] using Root.recovered_units hz a.succ
  · simpa [Root.OriginalData.node] using hq0

/-- The final phase box cannot contain an actual realization with all rods
strictly shorter than the target radius. -/
theorem exactRoot_no_smaller_in_final_box_of_check
    (hcheck : IsolationCriterion.check = true)
    (s : ℝ) (hs : 0 ≤ s) (hsr : s < radius)
    (q : Fin 42 → Point) (hq0 : q 0 = (1, 0))
    (hrods : ∀ e, sqDist (q (Root.OriginalData.edges e).1)
      (q (Root.OriginalData.edges e).2) ≤ s^2)
    (u : Fin 11 → ℝ) (hu : Localization.PhaseBox u)
    (hanchors : ∀ a, q (anchor a) = Geometry.Circle.CirclePhaseBall.point (u a)) : False := by
  have hz := Root.exactRoot_specification
  have ht : Root.recovered exactRoot 82 = radius^2 := by
    rw [Root.recovered_squaredRadius, Root.radius_squared]
  apply no_smaller_in_final_box hcheck (Root.recovered exactRoot) (Root.recovered_box hz)
    radius s Root.radius_positive.le hs hsr ht (Root.recovered_rods hz) ?_
    (recovered_kkt_work hz) q ?_ hrods u hu hanchors
  · intro a
    simpa [anchor, Root.OriginalData.anchors] using Root.recovered_units hz a.succ
  · simpa [Root.OriginalData.node] using hq0

end DiskCovering.N17.Lower.Candidate

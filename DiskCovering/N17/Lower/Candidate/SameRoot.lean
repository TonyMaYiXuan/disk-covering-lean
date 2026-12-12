module

public import DiskCovering.N17.Lower.Candidate.SameRootCriterion
public import DiskCovering.N17.Lower.Candidate.IsolationData

@[expose] public section

/-! Discharge the finite isolation criterion for the actual root. -/

namespace DiskCovering.N17.Lower.Candidate
open Root (exactRoot radius)
open Geometry.Basic (sqNorm)

open scoped BigOperators
open DiskCovering.N17.Lower.Candidate.IsolationForm

/-- Isolation for every actual realization in the original anchor ball;
the remaining nodes are unrestricted and no symmetry is assumed. -/
theorem exactRoot_isolated_in_ball
    (q : Fin 42 → Point) (hq0 : q 0 = (1, 0))
    (hrods : ∀ e, sqDist (q (Root.OriginalData.edges e).1)
      (q (Root.OriginalData.edges e).2) ≤ Root.recovered exactRoot 82)
    (hunit : ∀ a, sqNorm (q (anchor a)) = 1)
    (hball : (∑ a, sqDist (q (anchor a))
      (Root.OriginalData.node (Root.recovered exactRoot) (anchor a))) ≤ (27/250 : ℝ)^2) :
    q = Root.OriginalData.node (Root.recovered exactRoot) := by
  have hz := Root.exactRoot_specification
  apply isolate_original IsolationData.actual_check (Root.recovered exactRoot)
    (Root.recovered_box hz) (Root.recovered_rods hz) ?_ (recovered_kkt_work hz)
    q ?_ hrods hunit hball
  · intro a
    simpa [anchor, Root.OriginalData.anchors] using Root.recovered_units hz a.succ
  · simpa [Root.OriginalData.node] using hq0

/-- The same ball contains no realization with all rods strictly shorter
than the actual radius. -/
theorem exactRoot_no_smaller_in_ball
    (s : ℝ) (hs : 0 ≤ s) (hsr : s < radius)
    (q : Fin 42 → Point) (hq0 : q 0 = (1, 0))
    (hrods : ∀ e, sqDist (q (Root.OriginalData.edges e).1)
      (q (Root.OriginalData.edges e).2) ≤ s^2)
    (hunit : ∀ a, sqNorm (q (anchor a)) = 1)
    (hball : (∑ a, sqDist (q (anchor a))
      (Root.OriginalData.node (Root.recovered exactRoot) (anchor a))) ≤ (27/250 : ℝ)^2) : False := by
  have hz := Root.exactRoot_specification
  have ht : Root.recovered exactRoot 82 = radius^2 := by
    rw [Root.recovered_squaredRadius, Root.radius_squared]
  have hsq : s^2 < radius^2 := by nlinarith [Root.radius_positive]
  have hle : ∀ e, sqDist (q (Root.OriginalData.edges e).1)
      (q (Root.OriginalData.edges e).2) ≤ Root.recovered exactRoot 82 := by
    intro e
    rw [ht]
    exact (hrods e).trans hsq.le
  have he := exactRoot_isolated_in_ball q hq0 hle hunit hball
  have hbound := hrods (0 : Fin 63)
  rw [he, Root.recovered_rods hz, ht] at hbound
  linarith

theorem exactRoot_isolated_in_final_box
    (q : Fin 42 → Point) (hq0 : q 0 = (1, 0))
    (hrods : ∀ e, sqDist (q (Root.OriginalData.edges e).1)
      (q (Root.OriginalData.edges e).2) ≤ Root.recovered exactRoot 82)
    (u : Fin 11 → ℝ) (hu : Localization.PhaseBox u)
    (hanchors : ∀ a, q (anchor a) = Geometry.Circle.CirclePhaseBall.point (u a)) :
    q = Root.OriginalData.node (Root.recovered exactRoot) :=
  exactRoot_isolated_in_final_box_of_check IsolationData.actual_check
    q hq0 hrods u hu hanchors

theorem exactRoot_no_smaller_in_final_box
    (s : ℝ) (hs : 0 ≤ s) (hsr : s < radius)
    (q : Fin 42 → Point) (hq0 : q 0 = (1, 0))
    (hrods : ∀ e, sqDist (q (Root.OriginalData.edges e).1)
      (q (Root.OriginalData.edges e).2) ≤ s^2)
    (u : Fin 11 → ℝ) (hu : Localization.PhaseBox u)
    (hanchors : ∀ a, q (anchor a) = Geometry.Circle.CirclePhaseBall.point (u a)) : False :=
  exactRoot_no_smaller_in_final_box_of_check IsolationData.actual_check
    s hs hsr q hq0 hrods u hu hanchors

end DiskCovering.N17.Lower.Candidate

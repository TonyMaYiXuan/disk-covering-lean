module

public import DiskCovering.Exact.Interval.IntervalArithmetic
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.Geometry.UnitDiskVoronoi.Circle

@[expose] public section

/-!
An entire angular box lies in an anchor-isolation ball.  This proof uses
short-cap convexity: both endpoints lie in a disk of squared radius < 1, so
the intervening short arc lies there too.  No midpoint sample substitutes
for the interior of an arc, and the original midpoint-dot gate is unnecessary.

All finite inputs are rational; real unit anchors are supplied by the same
specified root whose coordinate intervals occur in the certificate.
-/

namespace DiskCovering.N20.Lower.Candidate.AnchorBall
open Geometry.Circle (CircularCap)
open Geometry.Basic (dot sqDist_eq sqNorm)

open scoped BigOperators
open Exact.Interval
open Geometry.UnitDiskVoronoi

abbrev PointBox := Bounds × Bounds

def ContainsPoint (b : PointBox) (p : Point) : Prop :=
  Contains b.1 p.1 ∧ Contains b.2 p.2

def circleBox (u : ℚ) : PointBox :=
  (⟨(Exact.Interval.RationalTrig.cosTurnBounds u).1, (Exact.Interval.RationalTrig.cosTurnBounds u).2⟩,
   ⟨(Exact.Interval.RationalTrig.sinTurnBounds u).1, (Exact.Interval.RationalTrig.sinTurnBounds u).2⟩)

theorem circleBox_contains (u : ℚ) (hu : 0 ≤ u ∧ u ≤ 1) :
    ContainsPoint (circleBox u) (boundaryPoint u) := by
  exact ⟨Exact.Interval.RationalTrig.cosTurn_enclosed u hu, Exact.Interval.RationalTrig.sinTurn_enclosed u hu⟩

def dotBox (a b : PointBox) : Bounds :=
  addBounds (mulBounds a.1 b.1) (mulBounds a.2 b.2)

theorem dotBox_contains {a b : PointBox} {p q : Point}
    (hp : ContainsPoint a p) (hq : ContainsPoint b q) :
    Contains (dotBox a b) (dot p q) :=
  addBounds_contains (mulBounds_contains hp.1 hq.1) (mulBounds_contains hp.2 hq.2)

def endpointUpper (reference : PointBox) (u : ℚ) : ℚ :=
  2 - 2 * (dotBox (circleBox u) reference).lo

def distanceUpper (reference : PointBox) (angle : Bounds) : ℚ :=
  max (endpointUpper reference angle.lo) (endpointUpper reference angle.hi)

theorem endpoint_le (reference : PointBox) (u : ℚ) (q : Point)
    (hu : 0 ≤ u ∧ u ≤ 1) (hq : ContainsPoint reference q) (hunit : sqNorm q = 1) :
    sqDist (boundaryPoint u) q ≤ (endpointUpper reference u : ℝ) := by
  have hlo := (dotBox_contains (circleBox_contains u hu) hq).1
  rw [sqDist_eq, boundaryPoint_sqNorm, hunit]
  dsimp [endpointUpper]
  push_cast
  linarith

def oneCheck (reference : PointBox) (angle : Bounds) : Bool :=
  decide (0 ≤ angle.lo ∧ angle.lo ≤ angle.hi ∧ angle.hi ≤ 1 ∧
    angle.hi - angle.lo ≤ 1/2 ∧
    0 ≤ distanceUpper reference angle ∧ distanceUpper reference angle < 1)

theorem oneCheck_sound (reference : PointBox) (angle : Bounds) (q : Point) (u : ℝ)
    (hc : oneCheck reference angle = true)
    (hq : ContainsPoint reference q) (hunit : sqNorm q = 1) (hu : Contains angle u) :
    sqDist (boundaryPoint u) q ≤ (distanceUpper reference angle : ℝ) := by
  unfold oneCheck at hc
  obtain ⟨hl0,hlh,hh1,hspan,hd0,hd1⟩ := of_decide_eq_true hc
  have hleft := endpoint_le reference angle.lo q
    ⟨hl0,hlh.trans hh1⟩ hq hunit
  have hright := endpoint_le reference angle.hi q
    ⟨hl0.trans hlh,hh1⟩ hq hunit
  have hleft' : sqDist (boundaryPoint (angle.lo : ℝ)) q ≤
      (distanceUpper reference angle : ℝ) :=
    hleft.trans (by exact_mod_cast (le_max_left
      (endpointUpper reference angle.lo) (endpointUpper reference angle.hi)))
  have hright' : sqDist (boundaryPoint (angle.hi : ℝ)) q ≤
      (distanceUpper reference angle : ℝ) :=
    hright.trans (by exact_mod_cast (le_max_right
      (endpointUpper reference angle.lo) (endpointUpper reference angle.hi)))
  have hd0R : (0 : ℝ) ≤ (distanceUpper reference angle : ℝ) := by exact_mod_cast hd0
  have hd1R : (distanceUpper reference angle : ℝ) < 1 := by exact_mod_cast hd1
  have hsq := Real.sq_sqrt hd0R
  have hcap := boundaryPoint_short_arc_cap hu.1 hu.2
    (by
      have hcast : ((angle.hi - angle.lo : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr hspan
      simpa using hcast)
  have h := Geometry.Circle.CircularCap.distance_le
    (boundaryPoint_sqNorm (angle.lo : ℝ)) (boundaryPoint_sqNorm (angle.hi : ℝ))
    (r := Real.sqrt (distanceUpper reference angle : ℝ))
    (by rwa [hsq]) (by rwa [hsq]) (by rwa [hsq]) hcap
  rwa [hsq] at h

structure Certificate (n : ℕ) where
  reference : Fin n → PointBox
  angle : Fin n → Bounds
  radius : ℚ

def check {n : ℕ} (c : Certificate n) : Bool :=
  decide (0 ≤ c.radius) && decide (∀ i, oneCheck (c.reference i) (c.angle i) = true) &&
    decide ((∑ i, distanceUpper (c.reference i) (c.angle i)) ≤ c.radius ^ 2)

theorem check_sound {n : ℕ} (c : Certificate n) (q : Fin n → Point) (u : Fin n → ℝ)
    (hc : check c = true)
    (hq : ∀ i, ContainsPoint (c.reference i) (q i))
    (hunit : ∀ i, sqNorm (q i) = 1)
    (hu : ∀ i, Contains (c.angle i) (u i)) :
    (∑ i, sqDist (boundaryPoint (u i)) (q i)) ≤ (c.radius : ℝ)^2 := by
  have hs : 0 ≤ c.radius ∧ (∀ i, oneCheck (c.reference i) (c.angle i) = true) ∧
      (∑ i, distanceUpper (c.reference i) (c.angle i)) ≤ c.radius^2 := by
    simpa only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hc
  calc
    _ ≤ ∑ i, (distanceUpper (c.reference i) (c.angle i) : ℝ) :=
      Finset.sum_le_sum (fun i _ => oneCheck_sound _ _ _ _ (hs.2.1 i)
        (hq i) (hunit i) (hu i))
    _ ≤ (c.radius : ℝ)^2 := by exact_mod_cast hs.2.2

end DiskCovering.N20.Lower.Candidate.AnchorBall

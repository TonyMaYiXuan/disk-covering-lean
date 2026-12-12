module

public import DiskCovering.N20.Lower.Residual.ForceSoundness
public import DiskCovering.Exact.Interval.IntervalArithmetic
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.Geometry.UnitDiskVoronoi.Circle

@[expose] public section

/-!
Exact arc support for the integer force leaves.  A positive linear functional
bounded below at the two ends of a short unit-circle arc is bounded below on
the entire arc.  The endpoint tests below are rational computations, with
their trigonometric meaning supplied by `RationalTrig`.
-/

namespace DiskCovering.N20.Lower.Residual.Forest
open Geometry.Circle (CircularCap cap_support_lower unit_pair_chord_level unit_pair_norm_sum unit_pair_orthogonal)
open Geometry.Basic (dot dot_comm sqDist_eq sqDist_pos sqNorm sqNorm_pos unitDisk_iff vadd vsub)

open Exact.Interval Geometry.UnitDiskVoronoi

/-- A positive supporting half-plane containing both ends of a short cap
contains that entire cap.  The positivity condition rules out the opposite
cap, where endpoint bounds alone would be insufficient. -/
theorem short_cap_support {a b c x : Point} {k : ℝ}
    (ha : sqNorm a = 1) (hb : sqNorm b = 1) (hk : 0 < k)
    (hca : k ≤ dot c a) (hcb : k ≤ dot c b)
    (hx : CircularCap a b x) : k ≤ dot c x := by
  let n := vadd a b
  let v := vsub a b
  have hnpos : 0 < dot c n := by
    have hn : dot c n = dot c a + dot c b := by
      dsimp [n, dot, vadd]
      ring
    linarith
  have hn : 0 < sqNorm n := by
    apply sqNorm_pos
    intro hz
    rw [hz] at hnpos
    norm_num [dot] at hnpos
  have hsum := unit_pair_norm_sum ha hb
  have horth := unit_pair_orthogonal ha hb
  have hlevel := unit_pair_chord_level ha hb
  have hunit := (unitDisk_iff x).mp hx.1
  have hcap : sqNorm n / 2 ≤ dot n x := by
    rw [← hlevel]
    exact hx.2
  by_cases hab : a = b
  · subst b
    have hax : 1 ≤ dot a x := by
      dsimp [n, dot, vadd, sqNorm] at hcap
      dsimp [sqNorm] at ha
      dsimp [dot]
      nlinarith
    have hd : sqDist x a ≤ 0 := by
      rw [sqDist_eq, ha, dot_comm x a]
      nlinarith
    have hxa : x = a := by
      by_contra hne
      have hp := sqDist_pos hne
      linarith
    simpa [hxa] using hca
  · have hv : 0 < sqNorm v := sqDist_pos hab
    have hs := cap_support_lower n v c x horth hn hv hsum hunit hcap hnpos.le
    have hA : dot c a = (dot c n + dot c v) / 2 := by
      dsimp [n, v, dot, vadd, vsub]
      ring
    have hB : dot c b = (dot c n - dot c v) / 2 := by
      dsimp [n, v, dot, vadd, vsub]
      ring
    have hmin : k ≤ (dot c n - |dot c v|) / 2 := by
      by_cases hc : 0 ≤ dot c v
      · rw [abs_of_nonneg hc]
        linarith [hB]
      · rw [abs_of_neg (lt_of_not_ge hc)]
        linarith [hA]
    exact hmin.trans hs

def supportBounds (normal : IntPoint) (u : ℚ) : Bounds :=
  addBounds
    (mulBounds (pointBounds (normal.x : ℚ))
      ⟨(Exact.Interval.RationalTrig.cosTurnBounds u).1, (Exact.Interval.RationalTrig.cosTurnBounds u).2⟩)
    (mulBounds (pointBounds (normal.y : ℚ))
      ⟨(Exact.Interval.RationalTrig.sinTurnBounds u).1, (Exact.Interval.RationalTrig.sinTurnBounds u).2⟩)

theorem supportBounds_contains (normal : IntPoint) (u : ℚ)
    (hu : 0 ≤ u ∧ u ≤ 1) :
    Contains (supportBounds normal u) (dot normal.real (boundaryPoint u)) := by
  have hcos : Contains ⟨(Exact.Interval.RationalTrig.cosTurnBounds u).1, (Exact.Interval.RationalTrig.cosTurnBounds u).2⟩
      (Real.cos (2 * Real.pi * u)) := Exact.Interval.RationalTrig.cosTurn_enclosed u hu
  have hsin : Contains ⟨(Exact.Interval.RationalTrig.sinTurnBounds u).1, (Exact.Interval.RationalTrig.sinTurnBounds u).2⟩
      (Real.sin (2 * Real.pi * u)) := Exact.Interval.RationalTrig.sinTurn_enclosed u hu
  have h := addBounds_contains
    (mulBounds_contains (pointBounds_contains (normal.x : ℚ)) hcos)
    (mulBounds_contains (pointBounds_contains (normal.y : ℚ)) hsin)
  simpa [supportBounds, dot, IntPoint.real, boundaryPoint] using h

/-- Check one exact integer half-plane on one entire rational turn interval.
The multiplier `1000` is QB/QA from the supplied twenty-disk forest. -/
def arcCheck (a : Cap) (I : Bounds) : Bool :=
  decide (0 ≤ I.lo ∧ I.lo ≤ I.hi ∧ I.hi ≤ 1 ∧ I.hi - I.lo ≤ 1/2 ∧
    0 < a.offset ∧
    (a.offset : ℚ) ≤ 1000 * (supportBounds a.normal I.lo).lo ∧
    (a.offset : ℚ) ≤ 1000 * (supportBounds a.normal I.hi).lo)

theorem arcCheck_sound (a : Cap) (I : Bounds) (u : ℝ)
    (hc : arcCheck a I = true) (hu : Contains I u) :
    (a.offset : ℝ) ≤ 1000 * dot a.normal.real (boundaryPoint u) := by
  unfold arcCheck at hc
  obtain ⟨hl0, hlh, hh1, hspan, hb, hl, hh⟩ := of_decide_eq_true hc
  have hlow := (supportBounds_contains a.normal I.lo ⟨hl0, hlh.trans hh1⟩).1
  have hhigh := (supportBounds_contains a.normal I.hi ⟨hl0.trans hlh, hh1⟩).1
  have hlR : (a.offset : ℝ) ≤ 1000 * ((supportBounds a.normal I.lo).lo : ℝ) := by
    exact_mod_cast hl
  have hhR : (a.offset : ℝ) ≤ 1000 * ((supportBounds a.normal I.hi).lo : ℝ) := by
    exact_mod_cast hh
  have hk : (0 : ℝ) < (a.offset : ℝ) / 1000 :=
    div_pos (by exact_mod_cast hb) (by norm_num)
  have hleft : (a.offset : ℝ) / 1000 ≤
      dot a.normal.real (boundaryPoint (I.lo : ℝ)) := by linarith
  have hright : (a.offset : ℝ) / 1000 ≤
      dot a.normal.real (boundaryPoint (I.hi : ℝ)) := by linarith
  have hx := boundaryPoint_short_arc_cap hu.1 hu.2
    (by
      have hcast : ((I.hi - I.lo : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr hspan
      simpa using hcast)
  have h := short_cap_support
    (boundaryPoint_sqNorm (I.lo : ℝ)) (boundaryPoint_sqNorm (I.hi : ℝ))
    hk hleft hright hx
  linarith

end DiskCovering.N20.Lower.Residual.Forest

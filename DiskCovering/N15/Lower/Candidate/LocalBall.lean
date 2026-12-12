module

public import DiskCovering.N15.Lower.Residual.AngleTree
public import DiskCovering.Exact.Interval.IntervalArithmetic
public import DiskCovering.Geometry.Circle.CircularCap

@[expose] public section

/-! Certify an entire LOCAL angle box inside the anchor ball.

Endpoint distances less than one imply the whole short circular cap lies in
the same disk (`CircularCap.distance_le`). This gives the same full-arc
meaning as the original midpoint-sign test, without sampling an arc or
requiring the reference anchor to be represented by an approximate angle.
-/

namespace DiskCovering.N15.Lower.Candidate
open Geometry.Circle (CircularCap)
open Geometry.Basic (dot dot_comm sqDist_eq sqNorm)

open Residual.Forest Geometry.UnitDiskVoronoi
open scoped BigOperators

structure AnchorBox where
  x : Exact.Interval.Bounds
  y : Exact.Interval.Bounds
  deriving Repr, DecidableEq

def AnchorBox.Contains (b : AnchorBox) (p : Point) : Prop :=
  Exact.Interval.Contains b.x p.1 ∧ Exact.Interval.Contains b.y p.2

def referenceAt (reference : Array AnchorBox) (i : Nat) : AnchorBox :=
  reference[i]?.getD ⟨⟨0,0⟩,⟨0,0⟩⟩

def endpointDot (reference : AnchorBox) (u : ℚ) : Exact.Interval.Bounds :=
  let co := Exact.Interval.RationalTrig.cosTurnBounds u
  let si := Exact.Interval.RationalTrig.sinTurnBounds u
  Exact.Interval.addBounds
    (Exact.Interval.mulBounds reference.x ⟨co.1,co.2⟩)
    (Exact.Interval.mulBounds reference.y ⟨si.1,si.2⟩)

theorem endpointDot_sound {reference : AnchorBox} {q : Point} {u : ℚ}
    (hq : reference.Contains q) (hu : 0 ≤ u ∧ u ≤ 1) :
    Exact.Interval.Contains (endpointDot reference u) (dot q (boundaryPoint u)) := by
  have hc := Exact.Interval.RationalTrig.cosTurn_enclosed u hu
  have hs := Exact.Interval.RationalTrig.sinTurn_enclosed u hu
  exact Exact.Interval.addBounds_contains
    (Exact.Interval.mulBounds_contains hq.1 hc)
    (Exact.Interval.mulBounds_contains hq.2 hs)

def anchorDistanceBound (reference : AnchorBox) (lo hi : ℚ) : ℚ :=
  max (2 - 2*(endpointDot reference lo).lo)
      (2 - 2*(endpointDot reference hi).lo)

def ballCheck (reference : Array AnchorBox) (b : AngleBox) : Bool :=
  decide (reference.size = 10) && b.checkSize 11 &&
  (List.finRange 10).all (fun i =>
    let lo := b.lower (i.val+1)
    let hi := b.upper (i.val+1)
    let d := anchorDistanceBound (referenceAt reference i.val) lo hi
    decide (0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 1 ∧ hi-lo < 1/2 ∧ 0 ≤ d ∧ d < 1)) &&
  decide ((∑ i : Fin 10,
    anchorDistanceBound (referenceAt reference i.val)
      (b.lower (i.val+1)) (b.upper (i.val+1))) < 169/10000)

/-- The two exact endpoint tests control every real intermediate turn. -/
theorem one_anchor_bound {reference : AnchorBox} {q : Point}
    {lo hi : ℚ} {u : ℝ}
    (hq : reference.Contains q) (hunit : sqNorm q = 1)
    (hdom : 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 1 ∧ hi-lo < 1/2)
    (hd : 0 ≤ anchorDistanceBound reference lo hi ∧
      anchorDistanceBound reference lo hi < 1)
    (hlo : (lo : ℝ) ≤ u) (hhi : u ≤ (hi : ℝ)) :
    sqDist (boundaryPoint u) q ≤ (anchorDistanceBound reference lo hi : ℝ) := by
  let d : ℝ := (anchorDistanceBound reference lo hi : ℝ)
  have hd0 : 0 ≤ d := by
    simpa only [d,Rat.cast_zero] using (Rat.cast_le (K := ℝ)).mpr hd.1
  have hd1 : d < 1 := by
    simpa only [d,Rat.cast_one] using (Rat.cast_lt (K := ℝ)).mpr hd.2
  have hdsq : (Real.sqrt d)^2 = d := Real.sq_sqrt hd0
  have hleft := endpointDot_sound hq ⟨hdom.1,hdom.2.1.trans hdom.2.2.1⟩
  have hright := endpointDot_sound hq ⟨hdom.1.trans hdom.2.1,hdom.2.2.1⟩
  have hlbound : (2 : ℝ)-2*((endpointDot reference lo).lo : ℝ) ≤ d := by
    have hq' : 2-2*(endpointDot reference lo).lo ≤
        anchorDistanceBound reference lo hi := le_max_left _ _
    simpa only [d,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr hq'
  have hrbound : (2 : ℝ)-2*((endpointDot reference hi).lo : ℝ) ≤ d := by
    have hq' : 2-2*(endpointDot reference hi).lo ≤
        anchorDistanceBound reference lo hi := le_max_right _ _
    simpa only [d,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr hq'
  have hleftDist : sqDist (boundaryPoint (lo : ℝ)) q ≤ (Real.sqrt d)^2 := by
    rw [sqDist_eq,boundaryPoint_sqNorm,hunit,dot_comm,hdsq]
    linarith [hleft.1]
  have hrightDist : sqDist (boundaryPoint (hi : ℝ)) q ≤ (Real.sqrt d)^2 := by
    rw [sqDist_eq,boundaryPoint_sqNorm,hunit,dot_comm,hdsq]
    linarith [hright.1]
  have hspan : (hi : ℝ)-(lo : ℝ) ≤ 1/2 := by
    simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr hdom.2.2.2.le
  have hcap := boundaryPoint_short_arc_cap hlo hhi hspan
  have h := Geometry.Circle.CircularCap.distance_le (boundaryPoint_sqNorm (lo : ℝ))
    (boundaryPoint_sqNorm (hi : ℝ)) (by rwa [hdsq]) hleftDist hrightDist hcap
  simpa only [hdsq] using h

/-- The complete 20-coordinate anchor Frobenius bound; all ten anchors use
the same incoming angle vector and the same exact reference configuration. -/
theorem ballCheck_sound {reference : Array AnchorBox} {b : AngleBox}
    (hcheck : ballCheck reference b = true)
    (q : Fin 10 → Point) (u : Nat → ℝ)
    (href : ∀ i, (referenceAt reference i.val).Contains (q i))
    (hunit : ∀ i, sqNorm (q i) = 1)
    (hbox : b.Contains 11 u) :
    (∑ i : Fin 10, sqDist (boundaryPoint (u (i.val+1))) (q i)) < 169/10000 := by
  simp only [ballCheck,Bool.and_eq_true_iff,decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨_,_⟩,hrows⟩,hsum⟩ := hcheck
  have hrow (i : Fin 10) := of_decide_eq_true
    (List.all_eq_true.mp hrows i (by simp))
  have hone (i : Fin 10) : sqDist (boundaryPoint (u (i.val+1))) (q i) ≤
      (anchorDistanceBound (referenceAt reference i.val)
        (b.lower (i.val+1)) (b.upper (i.val+1)) : ℝ) := by
    have hi : i.val+1 < 11 := by omega
    have hb := hbox (i.val+1) hi
    obtain ⟨ha,hab,hb1,hwidth,hd0,hd1⟩ := hrow i
    exact one_anchor_bound (href i) (hunit i)
      ⟨ha,hab,hb1,hwidth⟩ ⟨hd0,hd1⟩ hb.1 hb.2
  have hsumR : (∑ i : Fin 10,
      (anchorDistanceBound (referenceAt reference i.val)
        (b.lower (i.val+1)) (b.upper (i.val+1)) : ℝ)) < 169/10000 := by
    simpa only [Rat.cast_sum,Rat.cast_div,Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr hsum
  exact (Finset.sum_le_sum fun i _ => hone i).trans_lt hsumR

end DiskCovering.N15.Lower.Candidate

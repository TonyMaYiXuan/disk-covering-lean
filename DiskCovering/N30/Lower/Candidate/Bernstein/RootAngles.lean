module

import DiskCovering.N30.Configuration
import DiskCovering.N30.Root.Radius
public import DiskCovering.N30.Lower.Candidate.Bernstein.Scalar
meta import DiskCovering.N30.Lower.Candidate.Bernstein.Scalar

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.Bernstein
open Geometry.Basic (cross dot)

open DiskCovering.N30.Lower.Candidate.Stress Force.Stress Upper DiskCovering.Exact.Interval
open scoped BigOperators

def midpoints := angleMidCode.decode.getD #[]
def midpoint (j : Anchor) : ℚ := (midpoints.getD j.val 0 : ℚ)/10^12
def angularWidth : ℚ := 1/10^11
def midCos (j : Anchor) : Bounds := let b := DiskCovering.Exact.Interval.RationalTrig.cosRadianBounds (midpoint j); ⟨b.1,b.2⟩
def midSin (j : Anchor) : Bounds := let b := DiskCovering.Exact.Interval.RationalTrig.sinRadianBounds (midpoint j); ⟨b.1,b.2⟩
def anchorExpr (j : Anchor) := nodeExpr (Fin.natAdd 24 j)

def midDot (j : Anchor) := addBounds (mulBounds (midCos j) (anchorExpr j).1.box)
  (mulBounds (midSin j) (anchorExpr j).2.box)
def midCross (j : Anchor) := subBounds (mulBounds (midCos j) (anchorExpr j).2.box)
  (mulBounds (midSin j) (anchorExpr j).1.box)

theorem root_angle_checks : midpoints.size=16 ∧ (∀ j : Anchor, |midpoint j|≤7 ∧
    (anchorExpr j).1.safe=true ∧ (anchorExpr j).2.safe=true ∧ 0 < (midDot j).lo ∧
    absUpper (midCross j) ≤ (DiskCovering.Exact.Interval.RationalTrig.sinRadianBounds angularWidth).1) ∧
    ∀ j : Anchor, midpoint (j+1)-midpoint j+2*angularWidth+
      (if j.val=15 then 2*(314159265358979323847/10^20 : ℚ) else 0) ≤ originalCap := by native_decide

noncomputable section

def midPoint (j : Anchor) : Point := (Real.cos (midpoint j),Real.sin (midpoint j))
def anchorPoint (j : Anchor) := reference (anchorVertex j)
def liftedAngle (j : Anchor) := (midpoint j : ℝ) + Real.arcsin (cross (midPoint j) (anchorPoint j))

theorem anchorPoint_eq (j : Anchor) : anchorPoint j = pointAt z0 (anchorExpr j) := contact_ref _

theorem mid_measures (j : Anchor) :
    0 < dot (midPoint j) (anchorPoint j) ∧ |cross (midPoint j) (anchorPoint j)| ≤ Real.sin (angularWidth : ℝ) := by
  obtain ⟨hr,hx,hy,hd,ht⟩ := root_angle_checks.2.1 j
  have co : Contains (midCos j) (Real.cos (midpoint j : ℝ)) := DiskCovering.Exact.Interval.RationalTrig.cosRadian_enclosed _ hr
  have si : Contains (midSin j) (Real.sin (midpoint j : ℝ)) := DiskCovering.Exact.Interval.RationalTrig.sinRadian_enclosed _ hr
  have ax := Formula.sound Root.exactRoot_spec _ hx
  have ay := Formula.sound Root.exactRoot_spec _ hy
  have ds := addBounds_contains (mulBounds_contains co ax) (mulBounds_contains si ay)
  have dt := absUpper_sound (subBounds_contains (mulBounds_contains co ay) (mulBounds_contains si ax))
  have sw := (DiskCovering.Exact.Interval.RationalTrig.sinRadian_enclosed angularWidth (by norm_num [angularWidth])).1
  rw [anchorPoint_eq]
  exact ⟨(show (0:ℝ)<((midDot j).lo : ℝ) by exact_mod_cast hd).trans_le ds.1,
    dt.trans ((show (absUpper (midCross j) : ℝ)≤((DiskCovering.Exact.Interval.RationalTrig.sinRadianBounds angularWidth).1 : ℝ) by exact_mod_cast ht).trans sw)⟩

theorem cross_range (j : Anchor) :
    cross (midPoint j) (anchorPoint j) ∈ Set.Icc (-1:ℝ) 1 :=
  abs_le.mp ((mid_measures j).2.trans (Real.sin_le_one _))

theorem lifted_near (j : Anchor) : |liftedAngle j-(midpoint j : ℝ)| ≤ (angularWidth : ℝ) := by
  have hr := cross_range j
  have hb := abs_le.mp (mid_measures j).2
  have hw : (angularWidth : ℝ) ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
    constructor <;> norm_num [angularWidth] <;> linarith [Real.pi_gt_three]
  have hn : -(angularWidth : ℝ) ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := ⟨by linarith [hw.2],by linarith [hw.1]⟩
  rw [liftedAngle,add_sub_cancel_left]
  exact abs_le.mpr ⟨(Real.le_arcsin_iff_sin_le hn hr).mpr (by simpa using hb.1),
    (Real.arcsin_le_iff_le_sin hr hw).mpr hb.2⟩

theorem lifted_represents (j : Anchor) :
    (Real.cos (liftedAngle j),Real.sin (liftedAngle j))=reference (anchorVertex j) := by
  let a := midPoint j
  let q := anchorPoint j
  let y := cross a q
  let x := dot a q
  have hu : a.1^2+a.2^2=1 := Real.cos_sq_add_sin_sq _
  have hv : q.1^2+q.2^2=1 := anchor_unit j
  have hs : Real.sin (Real.arcsin y)=y := Real.sin_arcsin (cross_range j).1 (cross_range j).2
  have hxy : x^2+y^2=1 := by
    dsimp [x,y,dot,cross]
    linear_combination (q.1^2+q.2^2)*hu+hv
  have hc : Real.cos (Real.arcsin y)=x := by
    apply (sq_eq_sq₀ (Real.cos_arcsin_nonneg _) (mid_measures j).1.le).mp
    have htrig := Real.cos_sq_add_sin_sq (Real.arcsin y)
    rw [hs] at htrig
    linarith
  change (Real.cos ((midpoint j : ℝ)+Real.arcsin y),Real.sin ((midpoint j : ℝ)+Real.arcsin y))=q
  rw [Real.cos_add,Real.sin_add,hc,hs]
  apply Prod.ext
  · change a.1*x-a.2*y=q.1
    dsimp [x,y,dot,cross]
    linear_combination q.1*hu
  · change a.2*x+a.1*y=q.2
    dsimp [x,y,dot,cross]
    linear_combination q.2*hu

def cyclicGap (θ : Anchor → ℝ) (j : Anchor) := θ (j+1)-θ j + if j.val=15 then 2*Real.pi else 0

theorem lifted_gap (j : Anchor) : cyclicGap liftedAngle j ≤ (originalCap : ℝ) := by
  have ha := (abs_le.mp (lifted_near j)).1
  have hb := (abs_le.mp (lifted_near (j+1))).2
  have hh := root_angle_checks.2.2 j
  by_cases h : j.val=15
  · simp only [h,ite_true] at hh
    have he : (midpoint (j+1) : ℝ)-(midpoint j : ℝ)+2*(angularWidth : ℝ)+
        2*(314159265358979323847/10^20 : ℝ) ≤ (originalCap : ℝ) := by
      have bound : ((midpoint (j+1) - midpoint j + 2*angularWidth +
          2*(314159265358979323847/10^20) : ℚ) : ℝ) ≤ (originalCap : ℝ) := Rat.cast_le.mpr hh
      push_cast at bound
      exact bound
    rw [cyclicGap,ite_eq_left h]
    linarith [Real.pi_lt_d20]
  · simp only [ite_eq_right h,add_zero] at hh
    have he : (midpoint (j+1) : ℝ)-(midpoint j : ℝ)+2*(angularWidth : ℝ) ≤ (originalCap : ℝ) := by
      exact_mod_cast hh
    rw [cyclicGap,ite_eq_right h,add_zero]
    linarith

end
end DiskCovering.N30.Lower.Candidate.Bernstein

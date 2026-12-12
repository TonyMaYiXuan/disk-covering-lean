module

public import DiskCovering.Geometry.Circle.CircleTriangleSine
public import DiskCovering.Geometry.Basic.VectorAngle
public import DiskCovering.Geometry.Wheel.TwoDiskArcCalculus

@[expose] public section

/-!
A true view-angle obstruction for an actual unit-circle
arc. This module avoids an atan/cot branch argument: after expressing the
actual endpoint vectors in their midpoint frame, the impossible deep-point
case is a sum of two signed products. All scalar quantities below are tied to
the actual point p and actual unit-circle endpoints, not supplied angles.
-/

namespace DiskCovering.Geometry.Wheel.UnitArcView
open DiskCovering.Geometry.Basic (cross dot dot_comm dot_le_length_mul length length_nonneg length_sq sqNorm vsub)

open DiskCovering.Geometry.Wheel.PolarChordDistance DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Wheel.WheelTriangleGeometry
open Basic.VectorAngle DiskCovering.Geometry.Wheel.TwoDiskViewCalculus DiskCovering.Geometry.Wheel.TwoDiskArcCalculus
noncomputable section

def arcView (p : Point) (Q theta : ℝ) : ℝ :=
  angle (vsub (unitPoint Q) p) (vsub (unitPoint (Q+theta)) p)

def midpointProjection (p : Point) (Q theta : ℝ) : ℝ :=
  dot (unitPoint (Q+theta/2)) p

theorem frame_cross {e : Point} (he : sqNorm e = 1) (p q : Point) :
    cross (frame e p) (frame e q) = cross p q := by
  calc
    _ = sqNorm e * cross p q := by unfold frame sqNorm dot cross; ring
    _ = _ := by rw [he, one_mul]

theorem frame_unitPoint (M Q : ℝ) :
    frame (unitPoint M) (unitPoint Q) =
      (Real.cos (Q-M), Real.sin (Q-M)) := by
  apply Prod.ext <;> dsimp [frame, unitPoint, polarPoint, dot, cross]
  · rw [Real.cos_sub]; ring
  · rw [Real.sin_sub]; ring

theorem midpointProjection_le (p : Point) (Q theta : ℝ) :
    midpointProjection p Q theta ≤ length p := by
  have h := dot_le_length_mul (unitPoint (Q+theta/2)) p
  simpa only [midpointProjection, unitPoint_length, one_mul] using h

theorem endpoint_cross (p : Point) (Q theta : ℝ) :
    cross (vsub (unitPoint Q) p) (vsub (unitPoint (Q+theta)) p) =
      2*Real.sin (theta/2)*(Real.cos (theta/2)-midpointProjection p Q theta) := by
  let e := unitPoint (Q+theta/2)
  have he := unitPoint_sqNorm (Q+theta/2)
  have ha : frame e (unitPoint Q) = (Real.cos (theta/2), -Real.sin (theta/2)) := by
    rw [frame_unitPoint, show Q-(Q+theta/2) = -(theta/2) by ring,
      Real.cos_neg, Real.sin_neg]
  have hb : frame e (unitPoint (Q+theta)) = (Real.cos (theta/2), Real.sin (theta/2)) := by
    rw [frame_unitPoint, show Q+theta-(Q+theta/2) = theta/2 by ring]
  rw [← frame_cross he, frame_sub, frame_sub, ha, hb]
  dsimp [cross, vsub, frame, midpointProjection, e, dot]
  ring

theorem endpoint_dot (p : Point) (Q theta : ℝ) :
    dot (vsub (unitPoint Q) p) (vsub (unitPoint (Q+theta)) p) =
      (length p)^2 + (Real.cos (theta/2))^2 - (Real.sin (theta/2))^2 -
        2*Real.cos (theta/2)*midpointProjection p Q theta := by
  let e := unitPoint (Q+theta/2)
  have he := unitPoint_sqNorm (Q+theta/2)
  have ha : frame e (unitPoint Q) = (Real.cos (theta/2), -Real.sin (theta/2)) := by
    rw [frame_unitPoint, show Q-(Q+theta/2) = -(theta/2) by ring,
      Real.cos_neg, Real.sin_neg]
  have hb : frame e (unitPoint (Q+theta)) = (Real.cos (theta/2), Real.sin (theta/2)) := by
    rw [frame_unitPoint, show Q+theta-(Q+theta/2) = theta/2 by ring]
  have hn : (frame e p).1^2 + (frame e p).2^2 = (length p)^2 := by
    change sqNorm (frame e p) = (length p)^2
    rw [frame_sqNorm he, length_sq]
  rw [← frame_dot he, frame_sub, frame_sub, ha, hb]
  have hproj : (frame e p).1 = midpointProjection p Q theta := by
    dsimp [frame, midpointProjection, e]
    exact dot_comm p (unitPoint (Q+theta/2))
  dsimp [dot, vsub]
  rw [← hproj]
  nlinarith [hn]

theorem endpoint_cross_pos_of_behind {p : Point} {Q theta : ℝ}
    (ht0 : 0 < theta) (htpi : theta < Real.pi)
    (hp : length p < Real.cos (theta/2)) :
    0 < cross (vsub (unitPoint Q) p) (vsub (unitPoint (Q+theta)) p) := by
  rw [endpoint_cross]
  have hs := Real.sin_pos_of_pos_of_lt_pi
    (show 0 < theta/2 by linarith) (show theta/2 < Real.pi by linarith [Real.pi_pos])
  have hgap := (midpointProjection_le p Q theta).trans_lt hp
  exact mul_pos (mul_pos (by norm_num) hs) (sub_pos.mpr hgap)

theorem four_arcsin_lt_pi {r : ℝ} (hr0 : 0 < r) (hrhalf : r < 1/2) :
    4*Real.arcsin r < Real.pi := by
  have ha : Real.arcsin r < Real.pi/6 :=
    (Real.arcsin_lt_iff_lt_sin
      (show r ∈ Set.Icc (-1 : ℝ) 1 from ⟨by linarith, by linarith⟩)
      (show Real.pi/6 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)).2
      (by simpa only [Real.sin_pi_div_six] using hrhalf)
  linarith [Real.pi_pos]

theorem height_le_chord {r theta : ℝ}
    (ht0 : 0 ≤ theta) (htpi : theta ≤ Real.pi) :
    height r theta ≤ Real.cos (theta/2) := by
  have hc : 0 ≤ Real.cos (theta/4) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsub : 0 ≤ 2*Real.cos (theta/4)*Real.sqrt (r^2-(Real.sin (theta/4))^2) := by positivity
  unfold height
  linarith

theorem quarter_sine_bounds {r theta : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (ht : theta ∈ Set.Icc (0 : ℝ) (4*Real.arcsin r)) :
    0 ≤ Real.sin (theta/4) ∧ Real.sin (theta/4) ≤ r := by
  have harg0 : 0 ≤ theta/4 := by linarith [ht.1]
  have hargA : theta/4 ≤ Real.arcsin r := by linarith [ht.2]
  have hargPi : theta/4 ≤ Real.pi/2 := hargA.trans (Real.arcsin_le_pi_div_two r)
  refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi harg0 (by linarith [Real.pi_pos]), ?_⟩
  have hs := Real.monotoneOn_sin
    (show theta/4 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith [Real.pi_pos],hargPi⟩)
    (Real.arcsin_mem_Icc r) hargA
  simpa only [Real.sin_arcsin (by linarith : -1 ≤ r) hr1] using hs

theorem scaled_view_trig {r theta : ℝ} (hr0 : 0 < r)
    (hs : 0 ≤ Real.sin (theta/4)) (hsr : Real.sin (theta/4) ≤ r) :
    r^2*Real.cos (2*view r (theta/2)) =
        (Real.sqrt (r^2-(Real.sin (theta/4))^2))^2-(Real.sin (theta/4))^2 ∧
      r^2*Real.sin (2*view r (theta/2)) =
        2*Real.sin (theta/4)*Real.sqrt (r^2-(Real.sin (theta/4))^2) := by
  let s := Real.sin (theta/4)
  let q := Real.sqrt (r^2-s^2)
  let g := view r (theta/2)
  have hrne := ne_of_gt hr0
  have hrat : s/r ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor
    · exact (le_div_iff₀ hr0).2 (by dsimp [s]; linarith)
    · exact (div_le_iff₀ hr0).2 (by dsimp [s]; simpa using hsr)
  have hsin : Real.sin g = s/r := by
    dsimp [g, view, s]
    rw [show theta/2/2 = theta/4 by ring]
    exact Real.sin_arcsin hrat.1 hrat.2
  have hsq : q^2 = r^2-s^2 := Real.sq_sqrt (by dsimp [s]; nlinarith [hs, hsr])
  have hcos0 : 0 ≤ Real.cos g := Real.cos_arcsin_nonneg _
  have hcircle := Real.sin_sq_add_cos_sq g
  rw [hsin] at hcircle
  have hcircleScaled := congrArg (fun z : ℝ => r^2*z) hcircle
  have hsinScaled : r^2*(s/r)^2 = s^2 := by field_simp [hrne]
  have hcos : r*Real.cos g = q := by
    have hsqcos : (r*Real.cos g)^2 = q^2 := by
      rw [mul_add] at hcircleScaled
      rw [hsinScaled] at hcircleScaled
      nlinarith [hcircleScaled, hsq]
    nlinarith [hsqcos, mul_nonneg hr0.le hcos0, Real.sqrt_nonneg (r^2-s^2)]
  constructor
  · change r^2*Real.cos (2*g) = q^2-s^2
    rw [Real.cos_two_mul]
    have hcsq := congrArg (fun z : ℝ => z^2) hcos
    nlinarith [hcsq, hsq]
  · change r^2*Real.sin (2*g) = 2*s*q
    rw [Real.sin_two_mul, hsin]
    have hsinr : r*(s/r) = s := by field_simp [hrne]
    calc
      _ = 2*(r*(s/r))*(r*Real.cos g) := by ring
      _ = _ := by rw [hsinr, hcos]

/-- Pure algebra for the aligned-radius comparison. The second nonpositive
term measures how far p's midpoint projection falls below its actual norm. -/
theorem deep_view_factor (s c q t X : ℝ) :
    (2*(2*s*c)*((c^2-s^2)-X))*(q^2-s^2) -
      (t^2+(c^2-s^2)^2-(2*s*c)^2-2*(c^2-s^2)*X)*(2*s*q) =
      -2*s*((c^2-s^2)-t-2*c*q)*(q*((c^2-s^2)-t)+2*c*s^2) -
        4*s*(t-X)*(c-q)*(c*q+s^2) := by ring

/-- A concrete endpoint view of at least twice g_r(theta/2) forces the
radial h bound. The comparison uses the actual arccos angle of the endpoint
vectors, and no preselected polar angle or geometric extremum certificate. -/
theorem height_le_length_of_view {p : Point} {Q theta r : ℝ}
    (hr0 : 0 < r) (hrhalf : r < 1/2)
    (ht0 : 0 < theta) (htmax : theta ≤ 4*Real.arcsin r)
    (hview : 2*view r (theta/2) ≤ arcView p Q theta) :
    height r theta ≤ length p := by
  by_contra! hdeep
  have htpi : theta < Real.pi := htmax.trans_lt (four_arcsin_lt_pi hr0 hrhalf)
  have hbehind : length p < Real.cos (theta/2) :=
    hdeep.trans_le (height_le_chord ht0.le htpi.le)
  have hcross := endpoint_cross_pos_of_behind (Q := Q) ht0 htpi hbehind
  let u := vsub (unitPoint Q) p
  let v := vsub (unitPoint (Q+theta)) p
  let s := Real.sin (theta/4)
  let c := Real.cos (theta/4)
  let q := Real.sqrt (r^2-s^2)
  let t := length p
  let X := midpointProjection p Q theta
  let g := view r (theta/2)
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi
    (show 0 < theta/4 by linarith) (show theta/4 < Real.pi by linarith [Real.pi_pos])
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [ht0, Real.pi_pos], by linarith [htpi, Real.pi_pos]⟩
  have hsr : s ≤ r := (quarter_sine_bounds hr0 (by linarith) ⟨ht0.le, htmax⟩).2
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q^2 = r^2-s^2 := Real.sq_sqrt (by nlinarith [hs, hsr])
  have hcircle : s^2+c^2 = 1 := Real.sin_sq_add_cos_sq _
  have hcq : 0 ≤ c-q := by nlinarith [hr0, hrhalf, hc, hq0, hq2, hcircle]
  have hC : Real.cos (theta/2) = c^2-s^2 := by
    rw [show theta/2 = 2*(theta/4) by ring, Real.cos_two_mul]
    dsimp [s,c] at hcircle ⊢
    linarith [hcircle]
  have hS : Real.sin (theta/2) = 2*s*c := by
    rw [show theta/2 = 2*(theta/4) by ring, Real.sin_two_mul]
  have hg0 : 0 ≤ g := by
    have h := Real.arcsin_le_arcsin (div_nonneg hs.le hr0.le)
    simpa only [Real.arcsin_zero, g, view, show theta/2/2 = theta/4 by ring] using h
  have hangle := angle_mem_Icc u v
  have hdiff : 0 ≤ angle u v-2*g ∧ angle u v-2*g ≤ Real.pi :=
    ⟨by change 2*g ≤ angle u v at hview; linarith,
      by linarith [hangle.2]⟩
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hdiff.1 hdiff.2
  have hprod := mul_nonneg (mul_nonneg (length_nonneg u) (length_nonneg v)) hsin
  have hcomparison : 0 ≤ cross u v*Real.cos (2*g)-dot u v*Real.sin (2*g) := by
    rw [Real.sin_sub] at hprod
    rw [cross_eq_of_nonneg hcross.le, gram u v]
    nlinarith [hprod]
  have hscaled := mul_nonneg (sq_nonneg r) hcomparison
  obtain ⟨hcosScaled, hsinScaled⟩ := scaled_view_trig hr0 hs.le hsr
  have halgebra : 0 ≤
      (2*(2*s*c)*((c^2-s^2)-X))*(q^2-s^2) -
        (t^2+(c^2-s^2)^2-(2*s*c)^2-2*(c^2-s^2)*X)*(2*s*q) := by
    have hid : r^2*(cross u v*Real.cos (2*g)-dot u v*Real.sin (2*g)) =
        cross u v*(r^2*Real.cos (2*g))-dot u v*(r^2*Real.sin (2*g)) := by ring
    rw [hid, hcosScaled, hsinScaled] at hscaled
    dsimp [u,v] at hscaled
    rw [endpoint_cross, endpoint_dot, hC, hS] at hscaled
    exact hscaled
  have hgap : 0 < (c^2-s^2)-t-2*c*q := by
    change t < Real.cos (theta/2)-2*c*q at hdeep
    rw [hC] at hdeep
    linarith
  have hCt : 0 < (c^2-s^2)-t := by
    have hnonneg : 0 ≤ 2*c*q := by positivity
    linarith
  have hsecond : 0 < q*((c^2-s^2)-t)+2*c*s^2 := by positivity
  have hfirstPos : 0 < 2*s*((c^2-s^2)-t-2*c*q)*(q*((c^2-s^2)-t)+2*c*s^2) :=
    mul_pos (mul_pos (mul_pos (by norm_num) hs) hgap) hsecond
  have hprojection : 0 ≤ t-X := sub_nonneg.mpr (midpointProjection_le p Q theta)
  have herror : 0 ≤ 4*s*(t-X)*(c-q)*(c*q+s^2) := by positivity
  rw [deep_view_factor] at halgebra
  linarith

end
end DiskCovering.Geometry.Wheel.UnitArcView

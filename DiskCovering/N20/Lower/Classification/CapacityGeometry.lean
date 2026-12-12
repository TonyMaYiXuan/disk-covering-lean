module

public import DiskCovering.N20.Lower.Classification.SupportLines
public import DiskCovering.Geometry.Circle.CircleArcConvexity
public import DiskCovering.Geometry.Basic.VectorAngle
public import DiskCovering.Geometry.Radial.RadialProjectionNonexpansive
public import DiskCovering.Geometry.Rod.Triangulation
public import DiskCovering.N20.Lower.Classification.SupportedCycle.AngularStep

@[expose] public section

/-!
Physical sources of the F and G direction capacities.  The boundary arc,
outer centre, common face witness, and points on supported edges are actual
coordinate points.  In particular the G estimate uses ONE outer centre for
every edge charged to that owner; it is not a separate allowance per edge.
-/

namespace DiskCovering.N20.Lower.Classification.CapacityGeometry
open Geometry.Radial (length_vsmul_nonneg sqDist_swap)
open Geometry.Basic (blend cross dot dot_comm dot_le_length_mul length length_le_of_sq_le length_nonneg length_sq sqDist_eq sqNorm sqNorm_pos vadd vsmul vsub)

open DiskCovering.N20.Lower.Classification.CapacityPoints DiskCovering.N20.Lower.Classification.RepeatGap DiskCovering.N20.Lower.Classification.SupportLines Geometry.Basic.VectorAngle Geometry.Wheel.RelativeBoundaryAngle

noncomputable section

theorem length_le_add_distance (x y : Point) :
    length x ≤ length y + length (vsub x y) := by
  have hC := dot_le_length_mul y (vsub x y)
  have hidentity : sqNorm x = sqNorm y + sqNorm (vsub x y) +
      2*dot y (vsub x y) := by
    unfold sqNorm dot vsub
    ring
  have hx := length_sq x
  have hy := length_sq y
  have hd := length_sq (vsub x y)
  have hx0 := length_nonneg x
  have hy0 := length_nonneg y
  have hd0 := length_nonneg (vsub x y)
  nlinarith [hidentity]

theorem length_le_add_of_sqDist {x y : Point} {r : ℝ}
    (hr : 0 ≤ r) (h : sqDist x y ≤ r^2) : length x ≤ length y+r := by
  have hd : length (vsub x y) ≤ r := length_le_of_sq_le hr h
  exact (length_le_add_distance x y).trans (add_le_add_right hd _)

theorem blend_sqDist_le {x y w : Point} {t r : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hx : sqDist x w ≤ r^2) (hy : sqDist y w ≤ r^2) :
    sqDist (blend t x y) w ≤ r^2 := by
  have hid : sqDist (blend t x y) w =
      t*sqDist x w+(1-t)*sqDist y w-t*(1-t)*sqDist x y := by
    unfold blend sqDist
    ring
  have hleft := mul_le_mul_of_nonneg_left hx ht0
  have hright := mul_le_mul_of_nonneg_left hy (show 0 ≤ 1-t by linarith)
  have herror : 0 ≤ t*(1-t)*sqDist x y := by
    apply mul_nonneg (mul_nonneg ht0 (by linarith))
    unfold sqDist
    positivity
  nlinarith [hid]

theorem unit_length (a : ℝ) : length (unitPoint a) = 1 := by
  have h := length_sq (unitPoint a)
  rw [unitPoint_sqNorm] at h
  nlinarith [length_nonneg (unitPoint a)]

/-- The inner radial root is forced by the two endpoints of the actual
responsibility interval.  No centre direction or radial equality is assumed. -/
theorem responsibility_radial_lower {U a lo hi : ℝ} {b : Point}
    (hU0 : 0 < U) (hU : U < 1/3)
    (ha0 : 0 ≤ a) (ha : a ≤ Real.arcsin U/Real.pi)
    (hspan : hi-lo = 2*Real.pi*a)
    (hlo : sqDist (unitPoint lo) b ≤ U^2)
    (hhi : sqDist (unitPoint hi) b ≤ U^2) :
    U*radialT U a ≤ length b := by
  let c := Real.cos (Real.pi*a)
  let q := Real.sqrt (U^2-Real.sin (Real.pi*a)^2)
  let m := unitPoint ((lo+hi)/2)
  have hphysical := physical_trig hU0 hU ha0 ha
  have hc0 : 0 ≤ c := hphysical.2.2.2.2.1
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q^2 = U^2-Real.sin (Real.pi*a)^2 :=
    Real.sq_sqrt hphysical.2.2.2.2.2
  have hsum : dot b (unitPoint lo)+dot b (unitPoint hi) = 2*c*dot b m := by
    calc
      _ = dot b (vadd (unitPoint lo) (unitPoint hi)) := by unfold dot vadd; ring
      _ = _ := by
        rw [Geometry.Circle.CircleArcConvexity.unit_pair_sum]
        have hangle : (hi-lo)/2 = Real.pi*a := by linarith
        rw [hangle]
        unfold dot vsmul
        ring
  have hA : 1+sqNorm b-2*dot b (unitPoint lo) ≤ U^2 := by
    simpa only [sqDist_eq,unitPoint_sqNorm,dot_comm (unitPoint lo) b] using hlo
  have hB : 1+sqNorm b-2*dot b (unitPoint hi) ≤ U^2 := by
    simpa only [sqDist_eq,unitPoint_sqNorm,dot_comm (unitPoint hi) b] using hhi
  have hdot : dot b m ≤ length b := by
    have h := dot_le_length_mul b m
    rw [unit_length, mul_one] at h
    exact h
  have hmul := mul_le_mul_of_nonneg_left hdot (show 0 ≤ 2*c by positivity)
  have hsq : (length b-c)^2 ≤ q^2 := by
    have hcircle := Real.sin_sq_add_cos_sq (Real.pi*a)
    have hnorm := length_sq b
    dsimp [c] at *
    nlinarith only [hA,hB,hsum,hmul,hq2,hcircle,hnorm]
  have hroot : c-q ≤ length b := by
    by_contra! hbad
    have hp := mul_pos (show 0 < c-length b-q by linarith)
      (show 0 < c-length b+q by linarith)
    nlinarith only [hsq,hp]
  have hid : U*radialT U a = c-q := by
    dsimp [radialT,c,q]
    field_simp [hU0.ne']
  rwa [hid]

theorem abs_cross (x y : Point) :
    |cross x y| = length x*length y*Real.sin (angle x y) := by
  by_cases h : 0 ≤ cross x y
  · rw [abs_of_nonneg h, cross_eq_of_nonneg h]
  · have hn : cross x y ≤ 0 := le_of_not_ge h
    rw [abs_of_nonpos hn, cross_eq_of_nonpos hn, neg_neg]

/-- Triangle inequality for the unoriented angle, derived from the exact
two-dimensional dot/cross composition identity. -/
theorem angle_triangle {x y z : Point}
    (hx : 0 < length x) (hy : 0 < length y) (hz : 0 < length z) :
    angle x z ≤ angle x y+angle y z := by
  by_cases hsum : Real.pi ≤ angle x y+angle y z
  · exact (angle_mem_Icc x z).2.trans hsum
  have hid : dot x y*dot y z-cross x y*cross y z = sqNorm y*dot x z := by
    unfold dot cross sqNorm
    ring
  have hbound : cross x y*cross y z ≤
      (length x*length y*Real.sin (angle x y))*
        (length y*length z*Real.sin (angle y z)) := by
    calc
      _ ≤ |cross x y*cross y z| := le_abs_self _
      _ = _ := by rw [abs_mul,abs_cross,abs_cross]
  rw [gram x y,gram y z,gram x z,← length_sq y] at hid
  have hpositive : 0 < length x*(length y)^2*length z := by positivity
  have hscaled :
      (length x*(length y)^2*length z)*Real.cos (angle x y+angle y z) ≤
      (length x*(length y)^2*length z)*Real.cos (angle x z) := by
    rw [Real.cos_add]
    nlinarith only [hid,hbound]
  have hcos : Real.cos (angle x y+angle y z) ≤ Real.cos (angle x z) :=
    (mul_le_mul_iff_right₀ hpositive).mp hscaled
  by_contra! hbad
  have hstrict := Real.cos_lt_cos_of_nonneg_of_le_pi
    (add_nonneg (angle_mem_Icc x y).1 (angle_mem_Icc y z).1)
    (angle_mem_Icc x z).2 hbad
  linarith

theorem angle_pos_smul {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : Point) :
    angle (vsmul s x) (vsmul t y) = angle x y := by
  unfold angle
  rw [length_vsmul_nonneg _ _ hs.le,length_vsmul_nonneg _ _ ht.le]
  congr 1
  have hd : dot (vsmul s x) (vsmul t y) = (s*t)*dot x y := by
    unfold dot vsmul
    ring
  rw [hd,show s*length x*(t*length y) = (s*t)*(length x*length y) by ring]
  simp only [mul_div_mul_left _ _ (mul_ne_zero hs.ne' ht.ne')]

/-- A real disk disjoint from the origin has its entire directional shadow
in the sharp asin(r/|w|) cap about its centre direction. -/
theorem ball_angle_le {w p : Point} {r : ℝ}
    (hr0 : 0 ≤ r) (hfar : r < length w)
    (hdist : sqDist p w ≤ r^2) :
    0 < length p ∧ angle w p ≤ Real.arcsin (r/length w) := by
  have hw : 0 < length w := lt_of_le_of_lt hr0 hfar
  have hp0 := length_nonneg p
  have hid : sqDist p w =
      (length p)^2+(length w)^2-2*length w*length p*Real.cos (angle w p) := by
    rw [sqDist_eq,← length_sq p,← length_sq w,dot_comm p w,gram w p]
    ring
  have hp : 0 < length p := by
    by_contra! hbad
    have he : length p = 0 := le_antisymm hbad hp0
    rw [he] at hid
    nlinarith [sq_nonneg r]
  have hc : 0 < Real.cos (angle w p) := by
    by_contra! hbad
    have hm := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 2*length w*length p by positivity) hbad
    nlinarith [sq_nonneg (length p)]
  have hhalf : angle w p ≤ Real.pi/2 := by
    by_contra! hbad
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi
      (by linarith [Real.pi_pos] : (0 : ℝ) ≤ Real.pi/2)
      (angle_mem_Icc w p).2 hbad
    rw [Real.cos_pi_div_two] at h
    linarith
  have hsin0 := Real.sin_nonneg_of_nonneg_of_le_pi
    (angle_mem_Icc w p).1 (angle_mem_Icc w p).2
  have hcircle := Real.sin_sq_add_cos_sq (angle w p)
  have hcomplete : sqDist p w =
      (length p-length w*Real.cos (angle w p))^2+
        (length w*Real.sin (angle w p))^2 := by
    nlinarith [congrArg (fun q : ℝ => (length w)^2*q) hcircle]
  have hs : length w*Real.sin (angle w p) ≤ r := by
    have hs0 : 0 ≤ length w*Real.sin (angle w p) := mul_nonneg hw.le hsin0
    nlinarith [sq_nonneg (length p-length w*Real.cos (angle w p))]
  have hquot : r/length w ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor
    · have hnonneg : 0 ≤ r/length w := div_nonneg hr0 hw.le
      linarith
    · exact (div_le_iff₀ hw).2 (by linarith)
  refine ⟨hp,(Real.le_arcsin_iff_sin_le
    ⟨by linarith [(angle_mem_Icc w p).1,Real.pi_pos],hhalf⟩ hquot).2 ?_⟩
  exact (le_div_iff₀ hw).2 (by simpa only [mul_comm] using hs)

theorem ball_direction_diameter {w p q : Point} {r : ℝ}
    (hr0 : 0 ≤ r) (hfar : r < length w)
    (hp : sqDist p w ≤ r^2) (hq : sqDist q w ≤ r^2) :
    angle p q ≤ 2*Real.arcsin (r/length w) := by
  obtain ⟨hp0,hpa⟩ := ball_angle_le hr0 hfar hp
  obtain ⟨hq0,hqa⟩ := ball_angle_le hr0 hfar hq
  have h := angle_triangle hp0 (lt_of_le_of_lt hr0 hfar) hq0
  rw [angle_symm p w] at h
  linarith

theorem witness_radial_lower {b w : Point} {U a : ℝ}
    (hU0 : 0 ≤ U) (hb : U*radialT U a ≤ length b)
    (hrod : sqDist b w ≤ U^2) : U*(radialT U a-1) ≤ length w := by
  have h := length_le_add_of_sqDist hU0 hrod
  linarith

theorem witness_angle_cap {b w p : Point} {U a : ℝ}
    (hU0 : 0 < U) (hU : U < 1/3)
    (ha0 : 0 ≤ a) (ha : a ≤ Real.arcsin U/Real.pi)
    (hb : U*radialT U a ≤ length b)
    (hrod : sqDist b w ≤ U^2) (hp : sqDist p w ≤ U^2) :
    0 < length p ∧ angle w p ≤ Real.pi*F U a := by
  have hT := radialT_gt_two hU0 hU ha0 ha
  have hrad := witness_radial_lower hU0.le hb hrod
  have hfar : U < length w := by nlinarith
  obtain ⟨hp0,hcap⟩ := ball_angle_le hU0.le hfar hp
  have hquot : U/length w ≤ 1/(radialT U a-1) := by
    apply (div_le_div_iff₀ (by linarith : 0 < length w)
      (by linarith : 0 < radialT U a-1)).2
    nlinarith only [hrad]
  have h := hcap.trans (Real.arcsin_le_arcsin hquot)
  have hid : Real.pi*F U a = Real.arcsin (1/(radialT U a-1)) := by
    unfold F
    field_simp [Real.pi_pos.ne']
  refine ⟨hp0,?_⟩
  rw [hid]
  exact h

theorem same_witness_direction_diameter {b w p q : Point} {U a : ℝ}
    (hU0 : 0 < U) (hU : U < 1/3)
    (ha0 : 0 ≤ a) (ha : a ≤ Real.arcsin U/Real.pi)
    (hb : U*radialT U a ≤ length b)
    (hrod : sqDist b w ≤ U^2)
    (hp : sqDist p w ≤ U^2) (hq : sqDist q w ≤ U^2) :
    angle p q ≤ 2*Real.pi*F U a := by
  obtain ⟨hp0,hpa⟩ := witness_angle_cap hU0 hU ha0 ha hb hrod hp
  obtain ⟨hq0,hqa⟩ := witness_angle_cap hU0 hU ha0 ha hb hrod hq
  have hrad := witness_radial_lower hU0.le hb hrod
  have hT := radialT_gt_two hU0 hU ha0 ha
  have hw : 0 < length w := by nlinarith
  have h := angle_triangle hp0 hw hq0
  rw [angle_symm p w] at h
  linarith

/-- The repeated-owner shadow has one G cap even when the points come from
different face witnesses.  Only their common physical owner is used. -/
theorem same_owner_direction_diameter {b p q : Point} {U a : ℝ}
    (hU0 : 0 < U) (hU : U < 1/3)
    (ha0 : 0 ≤ a) (ha : a ≤ Real.arcsin U/Real.pi)
    (hb : U*radialT U a ≤ length b)
    (hp : sqDist p b ≤ (2*U)^2) (hq : sqDist q b ≤ (2*U)^2) :
    angle p q ≤ 2*Real.pi*G U a := by
  have hT := radialT_gt_two hU0 hU ha0 ha
  have hfar : 2*U < length b := by nlinarith
  have hdiam := ball_direction_diameter (by positivity : 0 ≤ 2*U) hfar hp hq
  have hquot : (2*U)/length b ≤ 2/radialT U a := by
    apply (div_le_div_iff₀ (by linarith : 0 < length b) (by linarith : 0 < radialT U a)).2
    nlinarith only [hb]
  have ha' := Real.arcsin_le_arcsin hquot
  have hid : 2*Real.pi*G U a = 2*Real.arcsin (2/radialT U a) := by
    unfold G
    field_simp [Real.pi_pos.ne']
  rw [hid]
  linarith

theorem supported_edge_in_owner_disk {b w x y : Point} {U t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hb : sqDist b w ≤ U^2) (hx : sqDist x w ≤ U^2)
    (hy : sqDist y w ≤ U^2) : sqDist (blend t x y) b ≤ (2*U)^2 := by
  have hp := blend_sqDist_le ht0 ht1 hx hy
  have h := Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hp hb
  nlinarith only [h]

/-- A vertex within U of the origin gives the stronger acos endpoint cap.
The d²≥2U² hypothesis is a real radial inequality, discharged below by the
case-20 range; it is not a combinatorial or capacity premise. -/
theorem origin_endpoint_angle {w x : Point} {U : ℝ}
    (hU : 0 < U) (hx0 : 0 < length x) (hx : length x ≤ U)
    (hw : U < length w) (hfar : 2*U^2 ≤ (length w)^2)
    (hrod : sqDist x w ≤ U^2) :
    angle w x ≤ Real.arccos (length w/(2*U)) := by
  have hid : sqDist x w = (length x)^2+(length w)^2-
      2*length w*length x*Real.cos (angle w x) := by
    rw [sqDist_eq,← length_sq x,← length_sq w,dot_comm x w,gram w x]
    ring
  have hprod : 0 ≤ (U-length x)*((length w)^2-U^2-U*length x) := by
    apply mul_nonneg (sub_nonneg.mpr hx)
    have hm := mul_le_mul_of_nonneg_left hx hU.le
    nlinarith
  have hscaled : length w ≤ 2*U*Real.cos (angle w x) := by
    have hbase := mul_le_mul_of_nonneg_left hrod hU.le
    rw [hid] at hbase
    have hp : 0 < length w*length x := mul_pos (lt_trans hU hw) hx0
    by_contra! hbad
    have hstrict := mul_pos hp (sub_pos.mpr hbad)
    nlinarith only [hbase,hprod,hstrict]
  have hquot : length w/(2*U) ≤ Real.cos (angle w x) :=
    (div_le_iff₀ (by positivity : 0 < 2*U)).2 (by nlinarith only [hscaled])
  have h := Real.arccos_le_arccos hquot
  rw [Real.arccos_cos (angle_mem_Icc w x).1 (angle_mem_Icc w x).2] at h
  exact h

theorem angle_self_of_pos {x : Point} (hx : 0 < length x) : angle x x = 0 := by
  unfold angle
  have hdot : dot x x = (length x)^2 := by
    rw [length_sq]
    unfold dot sqNorm
    ring
  rw [hdot,pow_two,div_self (mul_ne_zero hx.ne' hx.ne'),Real.arccos_one]

theorem angle_zero_of_cross_dot {x y : Point}
    (hc : cross x y = 0) (hd : 0 < dot x y) : angle x y = 0 := by
  have h := Geometry.Wheel.WheelTriangleGeometry.cross_sq_add_dot_sq x y
  rw [hc,← length_sq x,← length_sq y] at h
  have hp0 : 0 ≤ length x*length y := mul_nonneg (length_nonneg x) (length_nonneg y)
  have he : dot x y = length x*length y := by nlinarith
  have hp : 0 < length x*length y := by linarith
  unfold angle
  rw [he,div_self hp.ne',Real.arccos_one]

private theorem cross_left_blend (x y : Point) (t : ℝ) :
    cross x (blend t x y) = (1-t)*cross x y := by
  unfold cross blend
  ring

private theorem cross_blend_right (x y : Point) (t : ℝ) :
    cross (blend t x y) y = t*cross x y := by
  unfold cross blend
  ring

private theorem cross_two_blends (x y : Point) (t s : ℝ) :
    cross (blend t x y) (blend s x y) = (t-s)*cross x y := by
  unfold cross blend
  ring

private theorem blend_pos {x y : Point} (hxy : 0 < cross x y)
    {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 < length (blend t x y) := by
  by_cases ht : t = 1
  · simpa [ht,blend] using (lengths_pos_of_cross_pos hxy).1
  · have h : 0 < cross x (blend t x y) := by
      rw [cross_left_blend]
      exact mul_pos (sub_pos.mpr (lt_of_le_of_ne ht1 ht)) hxy
    exact (lengths_pos_of_cross_pos h).2

private theorem angle_left_blend_le {x y : Point} (hxy : 0 < cross x y)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    angle x (blend t x y) ≤ angle x y := by
  by_cases hz : t = 0
  · simp [hz,blend]
  by_cases ho : t = 1
  · simp only [ho,blend,one_mul,sub_self,zero_mul,add_zero]
    rw [angle_self_of_pos (lengths_pos_of_cross_pos hxy).1]
    exact (angle_mem_Icc x y).1
  have hxp : 0 < cross x (blend t x y) := by
    rw [cross_left_blend]
    exact mul_pos (sub_pos.mpr (lt_of_le_of_ne ht1 ho)) hxy
  have hpy : 0 < cross (blend t x y) y := by
    rw [cross_blend_right]
    exact mul_pos (lt_of_le_of_ne ht0 (Ne.symm hz)) hxy
  have hadd := angle_add_of_cross_pos hxp hpy hxy
  linarith [(angle_mem_Icc (blend t x y) y).1]

private theorem angle_blend_right_le {x y : Point} (hxy : 0 < cross x y)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    angle (blend t x y) y ≤ angle x y := by
  by_cases hz : t = 0
  · simp only [hz,blend,zero_mul,sub_zero,one_mul,zero_add]
    rw [angle_self_of_pos (lengths_pos_of_cross_pos hxy).2]
    exact (angle_mem_Icc x y).1
  by_cases ho : t = 1
  · simp [ho,blend]
  have hxp : 0 < cross x (blend t x y) := by
    rw [cross_left_blend]
    exact mul_pos (sub_pos.mpr (lt_of_le_of_ne ht1 ho)) hxy
  have hpy : 0 < cross (blend t x y) y := by
    rw [cross_blend_right]
    exact mul_pos (lt_of_le_of_ne ht0 (Ne.symm hz)) hxy
  have hadd := angle_add_of_cross_pos hxp hpy hxy
  linarith [(angle_mem_Icc x (blend t x y)).1]

private theorem ordered_blends_angle_le {x y : Point} (hxy : 0 < cross x y)
    {t s : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1) :
    angle (blend t x y) (blend s x y) ≤ angle x y := by
  by_cases he : s = t
  · rw [he,angle_self_of_pos (blend_pos hxy (hs0.trans hst) ht1)]
    exact (angle_mem_Icc x y).1
  by_cases ht : t = 1
  · simpa [ht,blend] using angle_left_blend_le hxy hs0 (hst.trans ht1)
  by_cases hs : s = 0
  · simpa [hs,blend] using angle_blend_right_le hxy (hs0.trans hst) ht1
  have hxp : 0 < cross x (blend t x y) := by
    rw [cross_left_blend]
    exact mul_pos (sub_pos.mpr (lt_of_le_of_ne ht1 ht)) hxy
  have hpq : 0 < cross (blend t x y) (blend s x y) := by
    rw [cross_two_blends]
    exact mul_pos (sub_pos.mpr (lt_of_le_of_ne hst he)) hxy
  have hxq : 0 < cross x (blend s x y) := by
    rw [cross_left_blend]
    exact mul_pos (sub_pos.mpr ((lt_of_le_of_ne hst he).trans_le ht1)) hxy
  have hadd := angle_add_of_cross_pos hxp hpq hxq
  have hlast := angle_left_blend_le hxy hs0 (hst.trans ht1)
  linarith [(angle_mem_Icc x (blend t x y)).1]

private theorem positive_blends_angle_le {x y : Point} (hxy : 0 < cross x y)
    {t s : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    angle (blend t x y) (blend s x y) ≤ angle x y := by
  rcases le_total s t with hst | hts
  · exact ordered_blends_angle_le hxy hs0 hst ht1
  · rw [angle_symm]
    exact ordered_blends_angle_le hxy ht0 hts hs1

private theorem dot_blend_pos {w x y : Point} {t : ℝ}
    (hx : 0 < dot w x) (hy : 0 < dot w y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < dot w (blend t x y) := by
  have hid : dot w (blend t x y) = t*dot w x+(1-t)*dot w y := by
    unfold dot blend
    ring
  rw [hid]
  by_cases ht : t = 0
  · simpa [ht] using hy
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (lt_of_le_of_ne ht0 (Ne.symm ht)) hx)
      (mul_nonneg (by linarith) hy.le)

/-- All directions of an origin-avoiding straight segment lie between its
endpoint directions. This includes radial segments and endpoint parameters. -/
theorem segment_direction_diameter {x y : Point}
    (havoid : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → blend t x y ≠ (0,0))
    {t s : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    angle (blend t x y) (blend s x y) ≤ angle x y := by
  by_cases hp : 0 < cross x y
  · exact positive_blends_angle_le hp ht0 ht1 hs0 hs1
  by_cases hn : cross x y < 0
  · have hyx : 0 < cross y x := by unfold cross at *; linarith
    have h := positive_blends_angle_le hyx
      (show 0 ≤ 1-t by linarith) (show 1-t ≤ 1 by linarith)
      (show 0 ≤ 1-s by linarith) (show 1-s ≤ 1 by linarith)
    have hswap (a : ℝ) : blend (1-a) y x = blend a x y := by
      ext <;> unfold blend <;> dsimp <;> ring
    simpa only [hswap,angle_symm y x] using h
  have hc : cross x y = 0 := by linarith
  have hden := SupportedCycle.AngularStep.denominator_pos_of_segment havoid
  have hx : x ≠ (0,0) := by simpa [blend] using havoid 1 (by norm_num) (by norm_num)
  have hy : y ≠ (0,0) := by simpa [blend] using havoid 0 (by norm_num) (by norm_num)
  have hx0 : 0 < length x := Real.sqrt_pos.mpr (sqNorm_pos x hx)
  have hy0 : 0 < length y := Real.sqrt_pos.mpr (sqNorm_pos y hy)
  have hid := Geometry.Wheel.WheelTriangleGeometry.cross_sq_add_dot_sq x y
  rw [hc,← length_sq x,← length_sq y] at hid
  have hd : 0 < dot x y := by
    dsimp [SupportedCycle.AngularStep.denominator] at hden
    nlinarith [mul_pos hx0 hy0]
  have hxx : 0 < dot x x := by
    have hnorm := sqNorm_pos x hx
    unfold dot sqNorm at *
    nlinarith
  have hyy : 0 < dot y y := by
    have hnorm := sqNorm_pos y hy
    unfold dot sqNorm at *
    nlinarith
  have hxp := dot_blend_pos hxx hd ht0 ht1
  have hyp := dot_blend_pos (by rwa [dot_comm] : 0 < dot y x) hyy ht0 ht1
  have hpq := dot_blend_pos
    (by rwa [dot_comm] : 0 < dot (blend t x y) x)
    (by rwa [dot_comm] : 0 < dot (blend t x y) y) hs0 hs1
  have hpqC : cross (blend t x y) (blend s x y) = 0 := by
    rw [cross_two_blends,hc,mul_zero]
  rw [angle_zero_of_cross_dot hpqC hpq,angle_zero_of_cross_dot hc hd]

theorem ball_segment_avoids_origin {w x y : Point} {U : ℝ}
    (hU0 : 0 ≤ U) (hw : U < length w)
    (hx : sqDist x w ≤ U^2) (hy : sqDist y w ≤ U^2) :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → blend t x y ≠ (0,0) := by
  intro t ht0 ht1 he
  have h := (ball_angle_le hU0 hw (blend_sqDist_le ht0 ht1 hx hy)).1
  rw [he] at h
  simp [length,sqNorm] at h

/-- The actual origin-adjacent edge yields J. The same outer responsibility
arc and same BII witness occur in the F and acos terms. -/
theorem origin_edge_direction_diameter {b w x y : Point} {U a t s : ℝ}
    (hU0 : 0 < U) (hU : U < 2/7)
    (ha0 : 0 ≤ a) (ha : a ≤ Real.arcsin U/Real.pi)
    (hb : U*radialT U a ≤ length b) (hbUnit : 1-U ≤ length b)
    (hrod : sqDist b w ≤ U^2) (hx : sqDist x w ≤ U^2)
    (hy : sqDist y w ≤ U^2) (hnear : length x ≤ U)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    radialT U a ≤ 3 ∧
      angle (blend t x y) (blend s x y) ≤ 2*Real.pi*J U a := by
  have hUthird : U < 1/3 := by linarith
  have hT := radialT_gt_two hU0 hUthird ha0 ha
  have hrad := witness_radial_lower hU0.le hb hrod
  have hfar : U < length w := by nlinarith
  have hwlower : 1-2*U ≤ length w := by
    have h := length_le_add_of_sqDist hU0.le hrod
    linarith
  have hwupper : length w ≤ 2*U := by
    have h := length_le_add_of_sqDist hU0.le
      (show sqDist w x ≤ U^2 by simpa only [sqDist_swap] using hx)
    linarith
  have hthree : radialT U a ≤ 3 := by nlinarith
  have hfar2 : 2*U^2 ≤ (length w)^2 := by
    have hw0 := length_nonneg w
    have hsmall : 3*U/2 < 1-2*U := by linarith
    nlinarith [sq_nonneg U]
  obtain ⟨hx0,_⟩ := ball_angle_le hU0.le hfar hx
  obtain ⟨hy0,hycap⟩ := witness_angle_cap hU0 hUthird ha0 ha hb hrod hy
  have hxcap := origin_endpoint_angle hU0 hx0 hnear hfar hfar2 hx
  have hquot : (radialT U a-1)/2 ≤ length w/(2*U) := by
    apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity : 0 < 2*U)).2
    nlinarith only [hrad]
  have hacos := Real.arccos_le_arccos hquot
  have hxy := angle_triangle hx0 (lt_trans hU0 hfar) hy0
  rw [angle_symm x w] at hxy
  have hsegment := segment_direction_diameter
    (ball_segment_avoids_origin hU0.le hfar hx hy) ht0 ht1 hs0 hs1
  have hJ : 2*Real.pi*J U a =
      Real.pi*F U a+Real.arccos ((radialT U a-1)/2) := by
    unfold J F
    field_simp [Real.pi_pos.ne']
  refine ⟨hthree,?_⟩
  rw [hJ]
  linarith

end
end DiskCovering.N20.Lower.Classification.CapacityGeometry

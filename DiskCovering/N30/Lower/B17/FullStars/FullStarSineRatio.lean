module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.N30.Lower.B17.FullStars.FullStarSineRatio
open Real Set
noncomputable section

def ratio (u x : ℝ) : ℝ := sin (u*x)/sin x

private def slopeNum (u x : ℝ) : ℝ :=
  u*cos (u*x)*sin x-sin (u*x)*cos x

private def curveNum (u x : ℝ) : ℝ :=
  (1-u^2)*sin (u*x)*(sin x)^2-2*cos x*slopeNum u x

private theorem trig (u x : ℝ) :
    HasDerivAt (fun t:ℝ => sin (u*t)) (cos (u*x)*u) x ∧
    HasDerivAt (fun t:ℝ => cos (u*t)) (-sin (u*x)*u) x := by
  have h : HasDerivAt (fun t:ℝ=>u*t) u x := by simpa using (hasDerivAt_id x).const_mul u
  exact ⟨(hasDerivAt_sin _).comp x h,(hasDerivAt_cos _).comp x h⟩

private theorem slope_deriv (u x : ℝ) :
    HasDerivAt (slopeNum u) ((1-u^2)*sin (u*x)*sin x) x := by
  obtain ⟨s,c⟩:=trig u x
  have d:=(((c.const_mul u).mul (hasDerivAt_sin x)).sub (s.mul (hasDerivAt_cos x)))
  exact d.congr_deriv (by ring)

private theorem sin_square_deriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => sin y ^ 2) (2 * sin x * cos x) x := by
  rw [show (fun y : ℝ => sin y ^ 2) = sin * sin from
    funext (fun y => pow_two (sin y))]
  exact ((hasDerivAt_sin x).mul (hasDerivAt_sin x)).congr_deriv (by ring)

private theorem curve_deriv (u x : ℝ) :
    HasDerivAt (curveNum u) (u*(1-u^2)*cos (u*x)*(sin x)^2+2*sin x*slopeNum u x) x := by
  have sa:=(trig u x).1
  have h:=(((sa.const_mul (1-u^2)).mul (sin_square_deriv x)).sub
    (((hasDerivAt_cos x).const_mul 2).mul (slope_deriv u x)))
  exact h.congr_deriv (by ring)

private theorem factor {u : ℝ} (hu:u∈Icc (0:ℝ) 1) : 0≤1-u^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hu.2) (show 0≤1+u by linarith [hu.1])]

private theorem range_mul {u x : ℝ} (hu:u∈Icc (0:ℝ) 1) (hx:0≤x) :
    0≤u*x ∧ u*x≤x := ⟨mul_nonneg hu.1 hx,by simpa using mul_le_mul_of_nonneg_right hu.2 hx⟩

private theorem slope_pos {u : ℝ} (hu:u∈Icc (0:ℝ) 1) {x : ℝ} (hx:x∈Icc 0 Real.pi) :
    0≤slopeNum u x := by
  have mono : MonotoneOn (slopeNum u) (Icc 0 Real.pi) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun y _ => (slope_deriv u y).continuousAt.continuousWithinAt)
    · exact fun y _ => (slope_deriv u y).hasDerivWithinAt
    · intro y hy
      have h:=interior_subset hy
      obtain ⟨lo,hi⟩:=range_mul hu h.1
      exact mul_nonneg (mul_nonneg (factor hu) (sin_nonneg_of_nonneg_of_le_pi lo (hi.trans h.2)))
        (sin_nonneg_of_nonneg_of_le_pi h.1 h.2)
  simpa only [slopeNum,mul_zero,sin_zero,zero_mul,sub_zero] using
    mono (show (0:ℝ)∈Icc 0 Real.pi from ⟨le_rfl,pi_pos.le⟩) hx hx.1

private theorem curve_pos {u : ℝ} (hu:u∈Icc (0:ℝ) 1) {x : ℝ} (hx:x∈Icc 0 Real.pi) :
    0≤curveNum u x := by
  by_cases half:x≤Real.pi/2
  · have mono : MonotoneOn (curveNum u) (Icc 0 (Real.pi/2)) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun y _ => (curve_deriv u y).continuousAt.continuousWithinAt)
      · exact fun y _ => (curve_deriv u y).hasDerivWithinAt
      · intro y hy
        have h:=interior_subset hy
        have hyπ:y≤Real.pi:=by linarith [h.2,pi_pos]
        obtain ⟨lo,hi⟩:=range_mul hu h.1
        have c:=cos_nonneg_of_mem_Icc (show u*y∈Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [pi_pos],hi.trans h.2⟩)
        have s:=sin_nonneg_of_nonneg_of_le_pi h.1 hyπ
        have d:=slope_pos hu ⟨h.1,hyπ⟩
        exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hu.1 (factor hu)) c) (sq_nonneg _))
          (mul_nonneg (mul_nonneg (by norm_num) s) d)
    have m:=mono (show (0:ℝ)∈Icc 0 (Real.pi/2) from ⟨le_rfl,by positivity⟩) ⟨hx.1,half⟩ hx.1
    simpa [curveNum,slopeNum] using m
  · obtain ⟨lo,hi⟩:=range_mul hu hx.1
    have sn:=sin_nonneg_of_nonneg_of_le_pi lo (hi.trans hx.2)
    have cn:cos x≤0:=by
      have v:=cos_le_cos_of_nonneg_of_le_pi (show 0≤Real.pi/2 by positivity) hx.2 (le_of_not_ge half)
      simpa using v
    exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) cn)
      (slope_pos hu hx)).trans (mul_nonneg (mul_nonneg (factor hu) sn) (sq_nonneg _)))

private theorem first (u : ℝ) {x : ℝ} (hx:x∈Ioo 0 Real.pi) :
    HasDerivAt (ratio u) (slopeNum u x/(sin x)^2) x := by
  have s:=(trig u x).1
  exact (s.div (hasDerivAt_sin x) (sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne').congr_deriv
    (by unfold slopeNum;ring)

private theorem second (u : ℝ) {x : ℝ} (hx:x∈Ioo 0 Real.pi) :
    HasDerivAt (fun y=>slopeNum u y/(sin y)^2) (curveNum u x/(sin x)^3) x := by
  have hs:sin x≠0:=(sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
  refine ((slope_deriv u x).div (sin_square_deriv x) (pow_ne_zero _ hs)).congr_deriv ?_
  unfold curveNum
  field_simp [hs]

theorem nonneg {u x : ℝ} (hu:u∈Icc (0:ℝ) 1) (hx:x∈Ioo 0 Real.pi) : 0≤ratio u x := by
  obtain ⟨lo,hi⟩:=range_mul hu hx.1.le
  exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi lo (hi.trans hx.2.le)) (sin_pos_of_pos_of_lt_pi hx.1 hx.2).le

theorem monotone {u : ℝ} (hu:u∈Icc (0:ℝ) 1) : MonotoneOn (ratio u) (Ioo 0 Real.pi) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo _ _)
    (fun x hx => (first u hx).continuousAt.continuousWithinAt)
  · exact fun x hx => (first u (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    have h:=interior_subset hx
    exact div_nonneg (slope_pos hu ⟨h.1.le,h.2.le⟩) (sq_nonneg _)

theorem convex {u : ℝ} (hu:u∈Icc (0:ℝ) 1) : ConvexOn ℝ (Ioo 0 Real.pi) (ratio u) := by
  have inc : MonotoneOn (fun x=>slopeNum u x/(sin x)^2) (Ioo 0 Real.pi) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo _ _)
      (fun x hx => (second u hx).continuousAt.continuousWithinAt)
    · exact fun x hx => (second u (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      have h:=interior_subset hx
      exact div_nonneg (curve_pos hu ⟨h.1.le,h.2.le⟩) (pow_nonneg (sin_pos_of_pos_of_lt_pi h.1 h.2).le _)
  apply MonotoneOn.convexOn_of_deriv (convex_Ioo _ _)
  · exact fun x hx => (first u hx).continuousAt.continuousWithinAt
  · exact fun x hx => (first u (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx y hy h
    rw [(first u (interior_subset hx)).deriv,(first u (interior_subset hy)).deriv]
    exact inc (interior_subset hx) (interior_subset hy) h

end
end DiskCovering.N30.Lower.B17.FullStars.FullStarSineRatio

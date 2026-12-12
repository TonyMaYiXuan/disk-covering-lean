module

public import DiskCovering.N30.Lower.Classification.TwoFanRadialGeometry
public import DiskCovering.Energy.SupportCapacity.CircumcircleChordBudget
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenEar
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length vsub)

open TwoFan.Prices.Radial DiskCovering.N30.Lower.Classification.TwoFanRadialGeometry DiskCovering.N30.Lower.Classification.TwoFanFootprints
open scoped BigOperators
noncomputable section

def radial (a : ℝ) := (Q:ℝ)*Real.cos a-Real.sqrt (1-((Q:ℝ)*Real.sin a)^2)
def halfChord (j k a : ℝ) := Real.arcsin (k/(radial a-j))

/-- Both endpoints of the physical owner arc are retained. -/
theorem physical_radius {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho<upperRadius) (i : Fin D.B) :
    radial (D.halfArc i)≤(Q:ℝ)*length (D.center (D.boundary.owner i)) := by
  let a:=D.halfArc i
  have hq : 0<(Q:ℝ):=by norm_num [Q]
  have u : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have rt : Real.sqrt (1-((Q:ℝ)*Real.sin a)^2)=(Q:ℝ)*Real.sqrt (upperRadius^2-(Real.sin a)^2):=by
    have one : (Q:ℝ)^2*upperRadius^2=1:=by rw [←mul_pow,scale_identity]; norm_num
    rw [show 1-((Q:ℝ)*Real.sin a)^2=(Q:ℝ)^2*(upperRadius^2-(Real.sin a)^2) by linear_combination -one,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hq.le]
  have h:=(div_le_div_iff_of_pos_right u).mp (outer_root D hU i)
  unfold radial
  change (Q:ℝ)*Real.cos a-Real.sqrt (1-((Q:ℝ)*Real.sin a)^2)≤_
  rw [rt]
  linarith only [mul_le_mul_of_nonneg_left h hq.le]

/-- Split a common physical chord between the two endpoints. Concavity of
sine on the positive semicircle and the harmonic-arithmetic mean inequality
give a sum of two single-variable arcsines. -/
theorem chord {v w : Point} {j h k a b : ℝ} (k0 : 0<k)
    (left : radial a-j≤(Q:ℝ)*length v) (right : radial b-h≤(Q:ℝ)*length w)
    (lk : k≤radial a-j) (rk : k≤radial b-h)
    (rod : length (vsub v w)≤2*k*upperRadius) :
    DiskCovering.Geometry.Basic.VectorAngle.angle v w≤halfChord j k a+halfChord h k b := by
  let X:=radial a-j
  let Y:=radial b-h
  let A:=halfChord j k a
  let B:=halfChord h k b
  have xp : 0<X:=k0.trans_le lk
  have yp : 0<Y:=k0.trans_le rk
  have q0 : 0<(Q:ℝ):=by norm_num [Q]
  have x0 : 0<length v:=pos_of_mul_pos_right (xp.trans_le left) q0.le
  have a0 : 0≤A:=Real.arcsin_nonneg.mpr (div_nonneg k0.le xp.le)
  have b0 : 0≤B:=Real.arcsin_nonneg.mpr (div_nonneg k0.le yp.le)
  have a1 : A≤Real.pi/2:=Real.arcsin_le_pi_div_two _
  have b1 : B≤Real.pi/2:=Real.arcsin_le_pi_div_two _
  have sa : Real.sin A=k/X:=Real.sin_arcsin (by linarith only [div_nonneg k0.le xp.le]) ((div_le_one xp).mpr lk)
  have sb : Real.sin B=k/Y:=Real.sin_arcsin (by linarith only [div_nonneg k0.le yp.le]) ((div_le_one yp).mpr rk)
  have hmA : A ∈ Set.Icc 0 Real.pi := ⟨a0, by linarith only [a1, Real.pi_pos]⟩
  have hmB : B ∈ Set.Icc 0 Real.pi := ⟨b0, by linarith only [b1, Real.pi_pos]⟩
  have hw : (0 : ℝ) ≤ 1/2 := by norm_num
  have cv := strictConcaveOn_sin_Icc.concaveOn.2 hmA hmB hw hw (by norm_num)
  simp only [smul_eq_mul,sa,sb] at cv
  rw [show (1/2:ℝ)*A+(1/2:ℝ)*B=(A+B)/2 by ring] at cv
  have am : 2*k≤(X+Y)*((1/2)*(k/X)+(1/2)*(k/Y)):=by
    field_simp [xp.ne', yp.ne']
    nlinarith only [mul_nonneg k0.le (sq_nonneg (X-Y))]
  have geom := mul_le_mul_of_nonneg_left ((DiskCovering.N30.Lower.Classification.EightRim.chord (q:=w) x0).trans rod) q0.le
  have cap : (X+Y)*Real.sin (DiskCovering.Geometry.Basic.VectorAngle.angle v w/2)≤2*k:=by
    have hs : 0 ≤ Real.sin (DiskCovering.Geometry.Basic.VectorAngle.angle v w / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [(DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc v w).1])
        (by linarith only [(DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc v w).2, Real.pi_pos])
    have hlen : X + Y ≤ (Q : ℝ) * length v + (Q : ℝ) * length w := add_le_add left right
    have h := mul_le_mul_of_nonneg_right hlen hs
    have eq:=(scale_identity : (Q:ℝ)*upperRadius=1)
    nlinarith only [h,geom,congrArg (fun z : ℝ=>2*k*z) eq]
  change DiskCovering.Geometry.Basic.VectorAngle.angle v w≤A+B
  by_contra! bad
  have bigger:=Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith only [a0,b0,Real.pi_pos] : -(Real.pi/2)≤(A+B)/2)
    (by linarith only [(DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc v w).2] : DiskCovering.Geometry.Basic.VectorAngle.angle v w/2≤Real.pi/2)
    (by linarith only [bad] : (A+B)/2<DiskCovering.Geometry.Basic.VectorAngle.angle v w/2)
  linarith only [mul_lt_mul_of_pos_left (cv.trans_lt bigger) (add_pos xp yp),am,cap]

end
end DiskCovering.N30.Lower.Classification.EighteenEar

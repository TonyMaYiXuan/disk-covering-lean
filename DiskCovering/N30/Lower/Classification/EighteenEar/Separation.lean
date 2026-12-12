module

public import DiskCovering.N30.Lower.Classification.EighteenEar.Footprint
meta import DiskCovering.N30.Lower.Classification.EighteenEar.Footprint
import DiskCovering.Energy.Analytic.RadialEndpointCapacity
meta import DiskCovering.Energy.Analytic.RadialEndpointCapacity

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenEar
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_sq length_vsub_swap length_vsub_triangle sqDist_eq)

open TwoFan.Prices.Radial DiskCovering.N30.Lower.Classification.TwoFanRadialGeometry DiskCovering.N30.Lower.Classification.TwoFanFootprints
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount (length_vsub_zero length_le_radius_of_sqDist_le)
open scoped BigOperators

theorem radial_floor {a : ℝ} (a0 : 0≤a) (a1 : a≤0.219806) : 3.58632≤radial a := by
  have lo:=Real.one_sub_sq_div_two_le_cos (x:=a)
  have hi:=pow_le_pow_left₀ a0 a1 2
  have c : 0.97≤Real.cos a:=by linarith only [lo,hi]
  have q : (Q:ℝ)≥4.58632:=by norm_num [Q]
  have U : 0≤(Q:ℝ)*Real.cos a-((Q:ℝ)-1):=by
    norm_num [Q]
    linarith only [c]
  have b : 1-((Q:ℝ)*Real.sin a)^2≤((Q:ℝ)*Real.cos a-((Q:ℝ)-1))^2:=by
    have loss:=mul_nonneg (show 0≤2*(Q:ℝ)*((Q:ℝ)-1) by norm_num [Q])
      (sub_nonneg.mpr (Real.cos_le_one a))
    nlinarith only [loss,congrArg (fun t : ℝ=>(Q:ℝ)^2*t) (Real.sin_sq_add_cos_sq a)]
  unfold radial
  linarith only [Real.sqrt_le_iff.mpr ⟨U,b⟩,q]

theorem triangle (p q t : Point) :
    DiskCovering.Geometry.Basic.VectorAngle.angle p t≤DiskCovering.Geometry.Basic.VectorAngle.angle p q+DiskCovering.Geometry.Basic.VectorAngle.angle q t := by
  simp only [Energy.SupportCapacity.CircumcircleChordBudget.angle_eq_inner]
  exact InnerProductGeometry.angle_le_angle_add_angle _ _ _

theorem one_leg {p w : Point} {a j : ℝ} (wall : (1:ℝ)<radial a-j)
    (rad : radial a-j≤(Q:ℝ)*length p) (rod : sqDist w p≤upperRadius^2) :
    DiskCovering.Geometry.Basic.VectorAngle.angle p w≤halfChord j 1 a := by
  have u : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have q : 0<(Q:ℝ):=by norm_num [Q]
  have one:=scale_identity
  have pos : upperRadius<length p:=(mul_lt_mul_iff_right₀ q).mp (by rw [one]; linarith only [rad,wall])
  have ratio : upperRadius/length p≤1/(radial a-j):=by
    apply (div_le_div_iff₀ (u.trans pos) (by linarith only [wall])).mpr
    nlinarith only [mul_le_mul_of_nonneg_left rad u.le,congrArg (fun x : ℝ=>x*length p) one]
  exact (Energy.Analytic.RadialEndpointCapacity.rod_angle_cap u.le pos rod).trans (Real.arcsin_le_arcsin ratio)

/-- If the shared witness is close to the owner's inner radial tangent its
actual phase has at most 0.066 radians of freedom. -/
theorem small_phase {w o : Point} {a : ℝ} (ha : 0≤a ∧ a≤0.219806)
    (owner : radial a≤(Q:ℝ)*length o) (close : (Q:ℝ)*length w<radial a-0.98)
    (rod : sqDist w o≤upperRadius^2) : DiskCovering.Geometry.Basic.VectorAngle.angle w o≤0.066 := by
  let O:=(Q:ℝ)*length o
  let W:=(Q:ℝ)*length w
  let A:=DiskCovering.Geometry.Basic.VectorAngle.angle w o
  have q : 0<(Q:ℝ):=by norm_num [Q]
  have u : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have one:=scale_identity
  have d:=length_le_radius_of_sqDist_le u.le rod
  have ht:=length_vsub_triangle o w (0,0)
  rw [length_vsub_zero,length_vsub_zero,length_vsub_swap o w] at ht
  have rad : O-1≤W:=by
    dsimp [O,W]; linarith only [mul_le_mul_of_nonneg_left (show length o≤upperRadius+length w by linarith only [d,ht]) q.le,one]
  have base : 3.58632≤O:=(radial_floor ha.1 ha.2).trans owner
  have geometry : O^2+W^2-2*O*W*Real.cos A≤1:=by
    have e : sqDist w o=(length w)^2+(length o)^2-2*length w*length o*Real.cos A:=by
      rw [sqDist_eq,←length_sq,←length_sq,DiskCovering.Geometry.Basic.VectorAngle.gram]; ring
    have H:=mul_le_mul_of_nonneg_left rod (sq_nonneg (Q:ℝ))
    rw [←mul_pow,one,one_pow,e] at H
    dsimp only [W,O]; linarith only [H]
  have loss:=sub_nonneg.mpr (Real.cos_le_one A)
  have payment : O*(O-1)*(1-Real.cos A)≤W-(O-1):=by
    have a:=mul_le_mul_of_nonneg_left rad (show 0≤O by linarith only [base])
    nlinarith only [geometry,sq_nonneg (W-(O-1)),mul_le_mul_of_nonneg_right a loss]
  have gap : W-(O-1)<0.02:=by linarith only [close,owner]
  by_contra! far
  have rational : Exact.Interval.RationalTrig.checkCosRadian (66/1000) (-1) (997823/1000000)=true:=by native_decide
  have high:=(Exact.Interval.RationalTrig.cosRadianBounds_sound _ _ _ rational).2
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at high
  have mono:=Real.cos_le_cos_of_nonneg_of_le_pi (show (0:ℝ)≤0.066 by norm_num) (DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc w o).2 far.le
  have nonneg : 0.002177≤1-Real.cos A:=by linarith only [high,mono]
  have highO:=mul_le_mul base (show 2.58632≤O-1 by linarith only [base]) (by norm_num) (by linarith only [base])
  nlinarith only [mul_le_mul highO nonneg (by norm_num) (mul_nonneg (by linarith only [base] : 0≤O) (by linarith only [base] : 0≤O-1)),payment,gap]

end DiskCovering.N30.Lower.Classification.EighteenEar

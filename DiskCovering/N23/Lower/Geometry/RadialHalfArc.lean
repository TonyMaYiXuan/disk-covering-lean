module

public import DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope

@[expose] public section

/-! Two exact half-arc inequalities for the SAME original radius
variable. The quarter-radius comparison is algebraic in the actual
radial equation; the sine line is the continuous cubic lower bound on
the complete physical arc interval. No new trigonometric record.
-/
namespace DiskCovering.N23.Lower.Geometry.RadialHalfArc
open Root (U U_pos gapCap)
open Energy.SupportCapacity
noncomputable section

def scale : ℝ := 9973/20000

theorem radial_cosine_identity {a : ℝ} (ha : a∈physicalDomain U) :
    2*U*radialT U a*Real.cos (Real.pi*a)=
      U^2*(radialT U a)^2+1-U^2 := by
  have he : U*radialT U a+radialRoot U a=Real.cos (Real.pi*a) := by
    unfold radialT outerRadius
    field_simp [U_pos.ne']
    ring
  have hr:=(DiskCovering.N23.Lower.Geometry.EarCurvature.root_bounds ha).2.2
  rw [show radialRoot U a=Real.cos (Real.pi*a)-U*radialT U a by
    linarith only [he]] at hr
  nlinarith only [hr,Real.sin_sq_add_cos_sq (Real.pi*a)]

theorem quarter_cosine_lower {a : ℝ} (ha : a∈physicalDomain U) :
    (radialT U a)^2+15≤8*radialT U a*Real.cos (Real.pi*a) := by
  let T:=radialT U a
  have ht:=DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha
  have hT0 : 0≤T:=by dsimp only [T];linarith only [ht.2.2.1]
  have hT4 : T≤4:=by dsimp only [T];linarith only [ht.2.1]
  have hsq : T^2≤16:=by nlinarith only [hT0,hT4]
  have hprod:=mul_le_mul_of_nonneg_left hsq U_pos.le
  have hnonneg : 0≤4+U-U*T^2:=by
    linarith only [hprod,DiskCovering.N23.Lower.Geometry.EarCurvature.upper_lt_quarter]
  have hm:=mul_nonneg
    (show 0≤1-4*U by linarith only [DiskCovering.N23.Lower.Geometry.EarCurvature.upper_lt_quarter]) hnonneg
  have he:=radial_cosine_identity ha
  change 2*U*T*Real.cos (Real.pi*a)=U^2*T^2+1-U^2 at he
  have hscaled : U*0≤U*(8*T*Real.cos (Real.pi*a)-T^2-15) := by
    nlinarith only [hm,he]
  have h:=le_of_mul_le_mul_left hscaled U_pos
  change T^2+15≤8*T*Real.cos (Real.pi*a)
  linarith only [h]

theorem half_sine_square_upper {a : ℝ} (ha : a∈physicalDomain U) :
    (Real.sin (Real.pi*a/2))^2≤
      ((radialT U a-3)*(5-radialT U a))/(16*radialT U a) := by
  have hT0 : 0<radialT U a:=by
    linarith only [(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1]
  have hc:=quarter_cosine_lower ha
  have hh : Real.cos (Real.pi*a)=1-2*(Real.sin (Real.pi*a/2))^2 := by
    simpa only [show 2 * (Real.pi*a/2) = Real.pi*a by ring] using
      Real.cos_two_mul_eq_one_sub (Real.pi*a/2)
  rw [hh] at hc
  apply (le_div_iff₀ (by positivity : 0<16*radialT U a)).mpr
  nlinarith only [hc]

theorem half_sine_lower {a : ℝ} (ha : a∈physicalDomain U) :
    scale*Real.pi*a≤Real.sin (Real.pi*a/2) := by
  let x:=Real.pi*a/2
  have hx0 : 0≤x:=div_nonneg (mul_nonneg Real.pi_pos.le ha.1) (by norm_num)
  have haHi : a≤161/2000 := by
    have hmax:=DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap
    have hg : (gapCap : ℝ)≤161/2000:=by norm_num [gapCap]
    exact ha.2.trans (hmax.trans hg)
  have hpi : Real.pi≤22/7:=by linarith [Real.pi_lt_d20]
  have hxHi : x≤253/2000 := by
    have hh:=mul_le_mul hpi haHi ha.1 (by norm_num : (0 : ℝ)≤22/7)
    dsimp only [x]
    linarith only [hh]
  have hxSq : x^2≤81/5000 := by nlinarith only [hx0,hxHi]
  have hmul:=mul_le_mul_of_nonneg_right hxSq hx0
  have hline : (9973/10000 : ℝ)*x≤x-x^3/6 := by
    nlinarith only [hmul]
  have hs:=hline.trans (Real.sin_ge_sub_cube hx0)
  convert hs using 1
  dsimp only [scale,x]
  ring

end
end DiskCovering.N23.Lower.Geometry.RadialHalfArc

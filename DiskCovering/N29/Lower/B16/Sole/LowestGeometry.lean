module

public import DiskCovering.N29.Lower.B16.Sole.EndpointSum
meta import DiskCovering.N29.Lower.B16.Sole.EndpointSum

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice
open Geometry.Basic (dot length length_nonneg length_sq length_vsub_triangle sqNorm vsub)
open B17.Fan.B17Unit22.FanOuter DiskCovering.N29.Lower.Classification.B17Unit22.FanOuter DiskCovering.N29.Lower.Classification.TenInnerRadial B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open scoped Classical
noncomputable section

theorem knots : DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.cell .shell 0=⟨1209/800,254281/168000⟩ ∧
    DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.cell .provider 0=⟨2809/800,590281/168000⟩ ∧
    DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.price .shell 0=15411/20000 ∧ DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.price .provider 0=47757/50000 := by decide +kernel

theorem masses : DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.check .shell 0 (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.geometryDepth.get 0)=true ∧ DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.check .provider 0 (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.geometryDepth.get 1)=true ∧
    DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.check .shell 29 (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.geometryDepth.get 2)=true := by native_decide

private theorem inverse : Exact.Interval.InverseTrigUpper.acosCheck (999/1000) (1/20)=true ∧
    Exact.Interval.InverseTrigUpper.acosCheck (997/1000) (9/100)=true := by decide +kernel

theorem aligned_az (Y : Point) : |az Y|=Real.arccos (Y.1/length Y) := by
  rw [az,Geometry.Basic.SignedAngle.abs_value]
  change Real.arccos (dot axis Y/(length axis*length Y))=_
  norm_num [axis,length,sqNorm,dot]

/-- Every endpoint in the first true shell interval is also in the
first provider interval. The near-external tangency bounds both signed
angles of the actual disk, regardless of chirality. -/
theorem lowest_geometry (s : ℝ) (Y : Point)
    (shell : Exact.Interval.Contains (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.cell .shell 0) s) (owner : (q:ℝ)-1≤length Y)
    (near : length (vsub Y (s,0))≤2) :
    Exact.Interval.Contains (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.cell .provider 0) (length Y) ∧ |offset s 0 0 Y|≤18/25 := by
  rw [knots.1] at shell
  rw [knots.2.1]
  simp only [Exact.Interval.Contains,Rat.cast_div,Rat.cast_ofNat] at shell ⊢
  let u:=length Y
  let d:=length (vsub Y (s,0))
  have sl : (1209/800:ℝ)≤s:=shell.1
  have sh : s≤(254281/168000:ℝ):=shell.2
  have sp : 0<s:=by linarith
  have ul : (2809/800:ℝ)≤u:=by norm_num [q] at owner;exact owner
  have up : 0<u:=by linarith
  have h := length_vsub_triangle Y (s,0) (0,0)
  simp only [Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero] at h
  have side : length (s,0)=s:=by simp [length,sqNorm,Real.sqrt_sq sp.le]
  rw [side] at h
  have uh : u≤590281/168000:=by linarith only [h,near,sh]
  refine ⟨⟨ul,uh⟩,?_⟩
  have sq : u^2=Y.1^2+Y.2^2:=length_sq Y
  have ds : d^2=(Y.1-s)^2+Y.2^2:=by change (length (vsub Y (s,0)))^2=_;rw [length_sq];simp [sqNorm,vsub]
  have d0 : 0≤d:=length_nonneg _
  have cap : d^2≤4:=by nlinarith only [mul_nonneg (sub_nonneg.mpr near) (show 0≤2+d by linarith)]
  have xle : Y.1≤u:=by
    by_contra! bad
    have strict:=mul_pos (sub_pos.mpr bad) (show 0<Y.1+u by linarith)
    nlinarith only [sq,sq_nonneg Y.2,strict]
  have gap : 0≤u-s-(2809/800-254281/168000):=by linarith
  have small : u-Y.1≤1/300:=by
    by_contra! high
    have p:=mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ)<1209/800) sl) (show 0<u-Y.1-1/300 by linarith)
    have pad:=mul_nonneg gap (show 0≤u-s+(2809/800-254281/168000) by linarith)
    nlinarith only [p,pad,sl,ds,sq,cap]
  have diff : (u-Y.1)*(u+Y.1)≤(1/300)*(2*(590281/168000)):=mul_le_mul small (by linarith)
    (by linarith only [small,ul]) (by norm_num)
  have yy : |Y.2|≤4/25:=by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤4/25)).mp
    rw [sq_abs];nlinarith only [diff,sq]
  have xaxis : 999/1000≤Y.1/u:=(le_div_iff₀ up).mpr (by linarith only [ul,small])
  have legLow : 997/500≤Y.1-s:=by linarith only [ul,small,sh]
  have dp : 0<d:=by nlinarith only [legLow,ds,d0,sq_nonneg Y.2,sq_nonneg (Y.1-s-1)]
  have xarm : 997/1000≤(Y.1-s)/d:=(le_div_iff₀ dp).mpr (by change d≤2 at near;linarith only [near,legLow])
  have a : |az Y|≤1/20 := by
    rw [aligned_az]
    have lower : ((999/1000 : ℚ) : ℝ) ≤ Y.1/length Y := by
      simpa only [Rat.cast_div,Rat.cast_ofNat] using xaxis
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using Exact.Interval.InverseTrigUpper.acos_sound inverse.1 lower
  have b : |az (vsub Y (s,0))|≤9/100 := by
    rw [aligned_az]
    change Real.arccos ((Y.1-s)/d) ≤ _
    have lower : ((997/1000 : ℚ) : ℝ) ≤ (Y.1-s)/d := by
      simpa only [Rat.cast_div,Rat.cast_ofNat] using xarm
    simpa only [Rat.cast_div,Rat.cast_ofNat] using Exact.Interval.InverseTrigUpper.acos_sound inverse.2 lower
  have y : |s*Y.2/2|≤(254281/168000)*(4/25)/2 := by
    rw [abs_div,abs_mul,abs_of_pos sp,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (mul_le_mul sh yy (abs_nonneg _) (by norm_num)) (by norm_num)
  unfold offset;rw [sub_zero,sub_zero]
  have t:=abs_sub_le ((213/20)*az Y+(13/20)*az (vsub Y (s,0))) 0 (s*Y.2/2)
  have u':=abs_add_le ((213/20)*az Y) ((13/20)*az (vsub Y (s,0)))
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<213/20),abs_of_pos (by norm_num : (0:ℝ)<13/20)] at u'
  simp only [sub_zero,zero_sub,abs_neg] at t
  linarith only [t,u',a,b,y]
end
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice

module

public import DiskCovering.N30.Lower.B17.FullStars.FullStarArcRange
public import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxOuter
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.EdgeGeometry

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.FullStarCutRange
open Root (radius upperRadiusQ)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Switch.SeventeenProfile
open B18.Ears.B18Actual.TwoEars.Fan
open B18.Ears.B18Actual.TwoEars.Fan.Double (Box Fits)
open Rings.FourStep (gridSin zLow)
open scoped Classical

def rootCeil (s:ℚ):ℚ:=(⌊s*10^16⌋.toNat.sqrt+1:ℕ)/((10:ℚ)^8)
def footHi (x X:ℚ):ℚ:=min 0.22 (rootCeil ((1-(q-X)^2)/(0.9958*q*x)))
def certifiedFoot (l u:ℚ):Prop:=
  0<l ∧ u≤q ∧ 0≤footHi l u ∧ (footHi l u=0.22 ∨ 1≤(q-u)^2+0.9958*q*l*(footHi l u)^2)
instance (l u:ℚ):Decidable (certifiedFoot l u):=by unfold certifiedFoot;infer_instance
def trim (r:Box):Box:={r with T:=min r.T (footHi r.x r.X+footHi r.y r.Y+0.44)}
def upperSin (v:ℚ):ℚ:=(⌈1000000*(Exact.Interval.RationalTrig.sinRadianBounds v).2⌉:ℤ)/1000000
def zHigh (r:Box):ℚ:=max ((r.X-r.y)^2) ((r.Y-r.x)^2)+4*r.X*r.Y*(upperSin (r.T/2))^2

noncomputable section

theorem foot {l u:ℚ} {x a:ℝ} (cert:certifiedFoot l u) (fit:(l:ℝ)≤x ∧ x≤(u:ℝ))
    (f:B18.Ears.B18Actual.TwoEars.Fan.Single.Foot x a):a≤(footHi l u:ℝ):=by
  obtain ⟨lp,uq,pos,eq|more⟩:=cert
  · simpa only [eq,Rat.cast_ofScientific] using f.2.1
  by_contra! strict
  have leg:(q:ℝ)-(u:ℝ)≤(q:ℝ)-x:=sub_le_sub_left fit.2 _
  have sq:=pow_le_pow_left₀ (sub_nonneg.mpr (Rat.cast_le.mpr uq)) leg 2
  have hpos : (0:ℝ)≤(footHi l u:ℝ):=Rat.cast_nonneg.mpr pos
  have strictly:=sq_lt_sq' (by linarith only [hpos,strict]) strict
  have m:0<0.9958*(q:ℝ)*(l:ℝ):=by
    have p : (0:ℝ)<(l:ℝ):=Rat.cast_pos.mpr lp;have q0:0<(q:ℝ):=by norm_num [q,upperRadiusQ]
    positivity
  have lower:=mul_lt_mul_of_pos_left strictly m
  have larger:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left fit.1
    (by norm_num [q,upperRadiusQ]:0≤0.9958*(q:ℝ))) (sq_nonneg a)
  have exactBound:(1:ℝ)≤((q:ℝ)-(u:ℝ))^2+0.9958*(q:ℝ)*(l:ℝ)*(footHi l u:ℝ)^2:=by
    have h:=(Rat.cast_le (K:=ℝ)).mpr more
    push_cast at h
    exact h
  linarith only [exactBound,sq,larger,lower,f.2.2]

theorem clipped {g x y a b:ℝ} (r:Box) (fit:Fits r x y g) (ca:certifiedFoot r.x r.X)
    (cb:certifiedFoot r.y r.Y) (fa:B18.Ears.B18Actual.TwoEars.Fan.Single.Foot x a) (fb:B18.Ears.B18Actual.TwoEars.Fan.Single.Foot y b)
    (span:g≤a+b+0.44):Fits (trim r) x y g:=by
  refine ⟨fit.1,fit.2.1,fit.2.2.1,?_⟩
  simp only [trim,Rat.cast_min,Rat.cast_add,Rat.cast_ofScientific]
  exact le_min fit.2.2.2 (by linarith only [foot ca fit.1 fa,foot cb fit.2.1 fb,span])

theorem sine_upper {v:ℚ} (range:|v|≤7):Real.sin (v:ℝ)≤(upperSin v:ℝ):=by
  apply (Exact.Interval.RationalTrig.sinRadian_enclosed v range).2.trans
  apply Rat.cast_le.mpr
  unfold upperSin
  linarith only [Int.le_ceil (1000000*(Exact.Interval.RationalTrig.sinRadianBounds v).2)]

theorem upper_square {x y g z:ℝ} (r:Box) (fit:Fits r x y g) (rx:0≤r.x) (ry:0≤r.y)
    (l:0≤r.t) (u:r.T≤0.5654) (law:z=(x-y)^2+4*x*y*(Real.sin (g/2))^2):z≤(zHigh r:ℝ):=by
  obtain ⟨⟨xl,xu⟩,⟨yl,yu⟩,tl,tu⟩:=fit
  have t0 : (0:ℝ)≤(r.t:ℝ):=Rat.cast_nonneg.mpr l
  have t1:(r.T:ℝ)≤0.5654:=by
    have h:=(Rat.cast_le (K:=ℝ)).mpr u
    push_cast at h
    exact h
  have near:0≤x:=(Rat.cast_nonneg.mpr rx).trans xl
  have far:0≤y:=(Rat.cast_nonneg.mpr ry).trans yl
  have length:(x-y)^2≤max (((r.X:ℝ)-(r.y:ℝ))^2) (((r.Y:ℝ)-(r.x:ℝ))^2):=by
    rcases le_total x y with lt|lt
    · rw [←neg_sq (x-y),neg_sub];exact (pow_le_pow_left₀ (sub_nonneg.mpr lt) (sub_le_sub yu xl) 2).trans (le_max_right _ _)
    · exact (pow_le_pow_left₀ (sub_nonneg.mpr lt) (sub_le_sub xu yl) 2).trans (le_max_left _ _)
  have radius:=mul_le_mul xu yu far (near.trans xu)
  have limit:|r.T/2|≤7:=by
    have range:=Rat.cast_le.mp (tl.trans tu)
    rw [abs_of_nonneg (div_nonneg (l.trans range) (by norm_num))];linarith only [u]
  have upper:=sine_upper limit
  rw [Rat.cast_div,Rat.cast_ofNat] at upper
  have cmp:=Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [t0,tl,Real.pi_pos]:-(Real.pi/2)≤g/2)
    (by linarith only [t1,Real.pi_gt_d2]:(r.T:ℝ)/2≤Real.pi/2) (by linarith only [tu])
  have nonnegative:=Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [t0,tl]:0≤g/2)
    (by linarith only [tu,t1,Real.pi_gt_d2]:g/2≤Real.pi)
  have product:=mul_le_mul radius (pow_le_pow_left₀ nonnegative (cmp.trans upper) 2) (sq_nonneg _) ((mul_nonneg near far).trans radius)
  simp only [zHigh,Rat.cast_add,Rat.cast_max,Rat.cast_pow,Rat.cast_mul,Rat.cast_sub,Rat.cast_ofNat]
  linarith only [law,length,product]

end
end DiskCovering.N30.Lower.B17.FullStars.FullStarCutRange

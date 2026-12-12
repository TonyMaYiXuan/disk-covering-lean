module

public import DiskCovering.Energy.Analytic.TrigonometricCubic
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.EdgeGeometry

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarVariance
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_sq)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.Classification Classification.BoundaryFacePrices
open Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.ShortCaps Classification.OwnerEdgeGeometry K9.Shell.Ears.NinePath
noncomputable section

/-- A radial wall at the actual radius and a private boundary owner at the other end
give one bound on both endpoints of every ordinary, cut, or nonconsecutive owner pair. -/
theorem radius_gap {n : Nat} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (small : D.rho≤upperRadius) (i j : Fin D.B) :
    |K9.Shell.Ears.NinePath.Ring.outerRadius D i-K9.Shell.Ears.NinePath.Ring.outerRadius D j|≤9/10:=by
  have ur : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have uu : upperRadius≤1:=by norm_num [upperRadius,upperRadiusQ]
  have fee : upperRadius-upperRadius^2/2≤(9/10)*upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have progress : 0≤(upperRadius-D.rho)*(2-upperRadius-D.rho):=
    mul_nonneg (sub_nonneg.mpr small) (by linarith only [small,uu])
  have directed (a b : Fin D.B) :
      length (D.center (O D a))-length (D.center (O D b))≤(9/10)*upperRadius:=by
    let x:=length (D.center (O D a))
    have wall : x^2+D.rho^2≤1:=by
      dsimp only [x];rw [length_sq];linarith only [D.radial_wall (O D a)]
    have low : 1-D.rho≤length (D.center (O D b)):=boundary_center_far D.covering (D.boundary.owner_boundary b)
    have squeeze : D.rho^2≤2*(1-x):=by nlinarith only [wall,sq_nonneg (1-x)]
    change x-_≤_
    nlinarith only [low,squeeze,progress,fee]
  change |length (D.center (O D i))/upperRadius-length (D.center (O D j))/upperRadius|≤_
  rw [←sub_div,abs_div,abs_of_pos ur,div_le_iff₀ ur,abs_le]
  exact ⟨by linarith only [directed j i],directed i j⟩

theorem square_gap {n : Nat} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (small : D.rho≤upperRadius) (i j : Fin D.B) :
    (K9.Shell.Ears.NinePath.Ring.outerRadius D i-K9.Shell.Ears.NinePath.Ring.outerRadius D j)^2≤81/100:=by
  have h:=pow_le_pow_left₀ (abs_nonneg _) (radius_gap D small i j) 2
  rw [sq_abs] at h
  linarith only [h]

structure Foot (x a : ℝ) : Prop where
  nonneg : 0≤a
  upper : a≤0.22
  pin : x^2+(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)^2-1≤2*(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)*x*Real.cos a

theorem Foot.quartic {x a : ℝ} (e : Foot x a) (x0 : 0≤x) :
    ((Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-x)^2+(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)*x*(a^2-a^4/12)≤1:=by
  have c:=((abs_le.mp (Energy.Analytic.TrigonometricCubic.cosine_error 0 a)).2)
  simp only [zero_add,Energy.Analytic.TrigonometricCubic.cosine,Real.cos_zero,one_mul,Real.sin_zero,zero_mul,sub_zero,abs_of_nonneg e.nonneg] at c
  have q0 : 0≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ):=by norm_num [Classification.B17Profile.Switch.SeventeenProfile.q,upperRadiusQ]
  have cmp:=mul_le_mul_of_nonneg_left c (mul_nonneg q0 x0)
  nlinarith only [e.pin,cmp]

theorem foot {n : Nat} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (i : Fin D.B) (a : ℝ) (cap : |a|≤0.22)
    (rod : (length (D.center (O D i)))^2+1-upperRadius^2≤2*length (D.center (O D i))*Real.cos a) :
    Foot (K9.Shell.Ears.NinePath.Ring.outerRadius D i) |a|:=by
  have ur : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have q : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)=1/upperRadius:=by norm_num [Classification.B17Profile.Switch.SeventeenProfile.q,upperRadius,upperRadiusQ]
  refine ⟨abs_nonneg _,cap,?_⟩
  change (length (D.center (O D i))/upperRadius)^2+(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)^2-1≤
    2*(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)*(length (D.center (O D i))/upperRadius)*Real.cos |a|
  rw [q,Real.cos_abs]
  have id : ∀x:ℝ, (x/upperRadius)^2+(1/upperRadius)^2-1=(x^2+1-upperRadius^2)/upperRadius^2:=by
    intro x;field_simp [ur.ne']
  rw [id]
  apply (div_le_iff₀ (sq_pos_of_pos ur)).mpr
  convert rod using 1; field_simp [ur.ne']

theorem original_ordinary {n : Nat} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (small : D.rho<upperRadius) (i : Fin D.B) :
    ∃a b : ℝ,Foot (K9.Shell.Ears.NinePath.Ring.outerRadius D i) a ∧ Foot (K9.Shell.Ears.NinePath.Ring.outerRadius D (N D i)) b ∧
      edgeTurn D i≤a+b:=by
  obtain ⟨a,b,width,_,_,ac,bc,pa,pb⟩:=switch_phases D small i
  refine ⟨|a|,|b|,foot D i a (by norm_num; exact ac) pa,foot D (N D i) b (by norm_num; exact bc) pb,?_⟩
  change edgeTurn D i=b-a at width
  linarith only [width,neg_le_abs a,le_abs_self b]

theorem original_cut {n : Nat} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (small : D.rho<upperRadius) (i : Fin D.B) :
    ∃a b : ℝ,Foot (K9.Shell.Ears.NinePath.Ring.outerRadius D i) a ∧ Foot (K9.Shell.Ears.NinePath.Ring.outerRadius D (N D (N D i))) b ∧
      edgeTurn D i+edgeTurn D (N D i)≤a+b+0.44:=by
  obtain ⟨a,b,left,_,_,la,lb,pa,_⟩:=switch_phases D small i
  obtain ⟨c,d,right,_,_,lc,ld,_,pd⟩:=switch_phases D small (N D i)
  refine ⟨|a|,|d|,foot D i a (by norm_num; exact la) pa,foot D (N D (N D i)) d (by norm_num; exact ld) pd,?_⟩
  change edgeTurn D i=b-a at left
  change edgeTurn D (N D i)=d-c at right
  linarith only [left,right,neg_le_abs a,le_abs_self d,(abs_le.mp lb).2,(abs_le.mp lc).1]

end
end DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarVariance

module

public import DiskCovering.N30.Lower.B18.Fans.Four.Walk

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanFeet
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile
open Classification.BoundaryFacePrices DiskCovering.Geometry.UnitDiskVoronoi
open scoped Classical BigOperators
noncomputable section

def meanRadius (a b : Point):=Real.sqrt (length a*length b)/upperRadius

/-- Each switch already has an actual real phase and its original continuous
radial footprint. Pairing two such phases costs their common geometric mean. -/
theorem paired {a b α β : ℝ} (ha : 0<a) (hb : 0<b) (ca : |α|≤0.22) (cb : |β|≤0.22)
    (pa : a^2+1-upperRadius^2≤2*a*Real.cos α) (pb : b^2+1-upperRadius^2≤2*b*Real.cos β) :
    Ears.B18Actual.TwoEars.Fan.Single.Foot (Real.sqrt (a*b)/upperRadius) |(β-α)/2|:=by
  let g:=Real.sqrt (a*b)
  let t:=|(β-α)/2|
  have mean:=mean_radius_budget ha hb (ca.trans (by norm_num)) (cb.trans (by norm_num)) pa pb
  have limit : t≤0.22:=by
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp ca).1,(abs_le.mp ca).2,(abs_le.mp cb).1,(abs_le.mp cb).2]
  have c:=B16.OneDeep.quadratic_cos (abs_nonneg ((β-α)/2)) limit
  rw [Real.cos_abs] at c
  have charge:=mul_le_mul_of_nonneg_left c (show 0≤2*g by dsimp [g];positivity)
  have U0 : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have qq : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)=1/upperRadius:=by norm_num [Classification.B17Profile.Switch.SeventeenProfile.q,upperRadius,upperRadiusQ]
  refine ⟨abs_nonneg _,limit,?_⟩
  change ((Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-g/upperRadius)^2+0.9958*(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)*(g/upperRadius)*t^2≤1
  have raw : (1-g)^2+0.9958*g*t^2≤upperRadius^2:=by
    change g^2+1-upperRadius^2≤2*g*Real.cos ((β-α)/2) at mean
    nlinarith only [mean,charge]
  rw [qq]
  calc
    _=((1-g)^2+0.9958*g*t^2)/upperRadius^2:=by ring
    _≤1:=(div_le_one (sq_pos_of_pos U0)).mpr raw

variable {n : ℕ} (D : RadialStrictVoronoiCover n radius)

/-- The six phases of exactly three consecutive physical switches pair into
one endpoint footprint and two footprints at the same middle geometric mean. -/
theorem switches (i : Fin D.B) :
    let A:=point D i 0; let B:=point D i 1; let C:=point D i 2; let E:=point D i 3
    ∃ e m m' : ℝ, Ears.B18Actual.TwoEars.Fan.Single.Foot (meanRadius A E) e ∧
      Ears.B18Actual.TwoEars.Fan.Single.Foot (meanRadius B C) m ∧ Ears.B18Actual.TwoEars.Fan.Single.Foot (meanRadius B C) m' ∧
      DiskCovering.Geometry.Basic.SignedAngle.value A B+DiskCovering.Geometry.Basic.SignedAngle.value B C+DiskCovering.Geometry.Basic.SignedAngle.value C E≤2*e+2*m+2*m':=by
  have U:=D.rho_lt.trans radius_lt_upperRadius
  obtain ⟨a,b,one,ap,bp,ac,bc,af,bf⟩:=chart D i 0 U
  obtain ⟨c,d,two,cp,dp,cc,dc,cf,df⟩:=chart D i 1 U
  obtain ⟨e,f,three,ep,fp,ec,fc,ef,ff⟩:=chart D i 2 U
  refine ⟨|(f-a)/2|,|(e-b)/2|,|(d-c)/2|,
    paired ap fp (by norm_num; exact ac) (by norm_num; exact fc) af ff,
    paired bp ep (by norm_num; exact bc) (by norm_num; exact ec) bf ef,
    paired cp dp (by norm_num; exact cc) (by norm_num; exact dc) cf df,?_⟩
  rw [one,two,three]
  linarith only [le_abs_self ((f-a)/2),neg_le_abs ((e-b)/2),le_abs_self ((d-c)/2)]

end
end DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanFeet

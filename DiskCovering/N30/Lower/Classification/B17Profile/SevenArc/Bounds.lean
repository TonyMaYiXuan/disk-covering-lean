module

public import DiskCovering.N30.Lower.Classification.TwoFanMultiplicity
meta import DiskCovering.N30.Lower.Classification.TwoFanMultiplicity

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.SevenArc.SeventeenProfile
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N30.Lower.Classification.PhysicalRim DiskCovering.N30.Lower.Classification.TwoFanFootprints DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators
noncomputable section

private theorem angular {u L H q k ang : ℝ} (u0 : 0≤u) (u1 : u≤0.097)
    (rad : 5.17265+8*u≤L) (arc : ang≤Real.pi)
    (chord : L*Real.sin (ang/2)≤k) (h : 0.1≤H ∧ H≤1) (low : 0.05≤q)
    (hsin : q≤Real.sin H) (base : k<5.17265*q)
    (slope : 0.515*(5.17265+8*0.097)≤8*q) : ang≤2*H-1.03*u := by
  by_contra! large
  have mono:=Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi/2)≤H-0.515*u by linarith [Real.pi_pos])
    (show ang/2≤Real.pi/2 by linarith) (show H-0.515*u≤ang/2 by linarith)
  have lip:=Real.abs_sin_sub_sin_le H (H-0.515*u)
  rw [show H-(H-0.515*u)=0.515*u by ring,abs_of_nonneg (by positivity : 0≤0.515*u)] at lip
  have t : q-0.515*u≤Real.sin (ang/2):=by linarith only [mono,(abs_le.mp lip).2,hsin]
  have pos : 0≤q-0.515*u:=by linarith only [low,u1]
  have cost:=mul_le_mul rad t pos (by linarith only [rad,u0])
  have deriv : 0≤8*q-0.515*(5.17265+8*u):=by linarith only [slope,u1]
  nlinarith only [base,mul_nonneg u0 deriv,cost,chord]

variable {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R} {Q : Finset (Fin D.m)}
variable (P : Data D.center Q)

def mass (i : Fin P.size) := D.halfArc (owner D P i)

private theorem price (hU : D.rho<upperRadius) (i j : Fin P.size) {k H q : ℝ}
    (chord : length (vsub (carrier P i) (carrier P j))≤k*upperRadius)
    (h : 0.1≤H ∧ H≤1) (low : 0.05≤q) (hsin : q≤Real.sin H)
    (base : k<5.17265*q) (slope : 0.515*(5.17265+8*0.097)≤8*q) :
    DiskCovering.Geometry.Basic.VectorAngle.angle (carrier P i) (carrier P j)≤2*H-1.03*((mass P i)^2+(mass P j)^2) := by
  let s:=(mass P i)^2+(mass P j)^2
  have ur : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have m (a : Fin P.size) : (mass P a)^2≤0.219806^2:=
    pow_le_pow_left₀ (D.halfArc_pos _).le (half_cap D hU _) 2
  have rad:=add_le_add (witness_quadratic D hU P i) (witness_quadratic D hU P j)
  have lo : 5.17265+8*s≤(length (carrier P i)+length (carrier P j))/upperRadius := by
    apply (le_div_iff₀ ur).mpr
    have coeff : 5.17265*upperRadius≤2*(1-2*upperRadius):=by norm_num [upperRadius,upperRadiusQ]
    dsimp only [s,mass]
    linarith only [coeff,rad]
  have lenpos : 0<length (carrier P i):=by
    have r:=carrier_radius D P i
    have v : upperRadius<1/2 := by norm_num [upperRadius,upperRadiusQ]
    linarith only [r,hU,v]
  have geom:=(DiskCovering.N30.Lower.Classification.EightRim.chord (q:=carrier P j) lenpos).trans chord
  apply angular (u:=s) (L:=(length (carrier P i)+length (carrier P j))/upperRadius)
      (q:=q) (k:=k) (by dsimp only [s]; positivity) (by dsimp only [s]; linarith only [m i,m j]) lo
      (DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc _ _).2 ?_ h low hsin base slope
  rw [div_mul_eq_mul_div₀,div_le_iff₀ ur]
  exact geom

theorem short_price (hU : D.rho<upperRadius) (i : Fin P.size) :
    DiskCovering.Geometry.Basic.SignedAngle.value (carrier P i) (carrier P (finRotate P.size i)) ≤
      0.794-1.03*((mass P i)^2+(mass P (finRotate P.size i))^2) := by
  have h:=price P hU i (finRotate P.size i) (H:=0.397) (q:=0.38665) (k:=2)
    (by linarith only [hU,carrier_step D P i]) (by norm_num) (by norm_num)
    (by
      have c : Exact.Interval.RationalTrig.checkSinRadian (397/1000) (38665/100000) 1=true:=by native_decide
      have s:=(Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ c).1
      norm_num only [Rat.cast_ofNat,Rat.cast_div] at s
      convert s using 1 <;> norm_num)
    (by norm_num) (by norm_num)
  rw [←DiskCovering.Geometry.Basic.SignedAngle.abs_value] at h
  linarith only [h,le_abs_self (DiskCovering.Geometry.Basic.SignedAngle.value (carrier P i) (carrier P (finRotate P.size i)))]

theorem long_price (hU : D.rho<upperRadius) (i j : Fin P.size)
    (dist : length (vsub (carrier P i) (carrier P j))≤4*D.rho) :
    |DiskCovering.Geometry.Basic.SignedAngle.value (carrier P i) (carrier P j)| ≤
      1.769-1.03*((mass P i)^2+(mass P j)^2) := by
  rw [DiskCovering.Geometry.Basic.SignedAngle.abs_value]
  have h:=price P hU i j (H:=0.8845) (q:=0.77359) (k:=4)
    (by linarith only [hU,dist]) (by norm_num) (by norm_num)
    (by
      have c : Exact.Interval.RationalTrig.checkSinRadian (8845/10000) (77359/100000) 1=true:=by native_decide
      have s:=(Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ c).1
      norm_num only [Rat.cast_ofNat,Rat.cast_div] at s
      convert s using 1 <;> norm_num)
    (by norm_num) (by norm_num)
  linarith only [h]

theorem duplicated (hU : D.rho<upperRadius) {i j : Fin P.size} (eq : owner D P i=owner D P j) :
    DiskCovering.Geometry.Basic.SignedAngle.value (carrier P i) (carrier P j)≤0.573 := by
  have owners:=(owner_id D P i).symm.trans ((congrArg D.boundary.owner eq).trans (owner_id D P j))
  have a:=DiskCovering.N30.Lower.Classification.EightRim.common_turn D.radius_nonneg (DiskCovering.N30.Lower.Classification.EightRim.radius_le D hU)
    (boundary_center_far D.covering (P.support_outer i)) (carrier_rods D P i).2.2
    (show sqDist (carrier P j) (D.center (P.support i))≤D.rho^2 by rw [owners]; exact (carrier_rods D P j).2.2)
  rw [DiskCovering.Geometry.Basic.SignedAngle.turn,abs_div,abs_of_pos (by positivity : 0<2*Real.pi),div_le_iff₀ (by positivity)] at a
  linarith only [a,le_abs_self (DiskCovering.Geometry.Basic.SignedAngle.value (carrier P i) (carrier P j)),Real.pi_lt_d4]

end
end DiskCovering.N30.Lower.Classification.B17Profile.SevenArc.SeventeenProfile

module

public import DiskCovering.N30.Lower.B18.Fans.Four.Price
public import DiskCovering.N30.Lower.B18.Planar.Run

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Fans.Four.B18Actual.FourFanEnds
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross dot length length_nonneg length_sq sqDist_eq vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator
open Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.Rod.TwoLayerBoundaryCount Classification.BoundaryFacePrices K9.Shell.Ears.TwoEars.Fan TwoEars.Fan
open DiskCovering.Geometry.Wheel.PolarChordDistance DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking DiskCovering.Geometry.Basic.VectorAngle
open scoped Classical BigOperators
noncomputable section

/-- Two origin radii and the two legs from the very same shell point give
two cosine laws for the same end chord. All lengths here are in units of U. -/
theorem cosine_laws (t : Classification.B17Profile.Switch.SeventeenProfile.Tariff) (valid : DiskCovering.N30.Lower.B18.Fans.Four.B18Actual.FourFanPrice.Valid t) {a b x y g θ : ℝ} (ha : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1≤a) (hb : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1≤b)
    (x0 : 0≤x) (y0 : 0≤y) (xu : x≤2) (yu : y≤2)
    (g0 : 0≤g) (gu : g≤1.76) (t0 : 0≤θ) (tu : θ≤2*Real.pi)
    (chord : a^2+b^2-2*a*b*Real.cos g=x^2+y^2-2*x*y*Real.cos θ) :
    (t.m:ℝ)*g-t.b≤a*b*Real.sin g/2-(x*y*Real.sin θ/2+(t.angle:ℝ)*θ):=by
  let m:=(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1
  have m0 : 0≤m:=by norm_num [m,Classification.B17Profile.Switch.SeventeenProfile.q,upperRadiusQ]
  have z0:=mul_nonneg x0 y0
  have z4 : x*y≤4:=by nlinarith only [x0,y0,xu,yu]
  have ab : m*m≤a*b:=mul_le_mul ha hb m0 (m0.trans ha)
  have cos : Real.cos g=1-2*(Real.sin (g/2))^2:=by
    have c:=Real.cos_two_mul (g/2)
    rw [show 2*(g/2)=g by ring] at c
    nlinarith only [c,Real.sin_sq_add_cos_sq (g/2)]
  have chordLo : 4*m^2*(Real.sin (g/2))^2≤a^2+b^2-2*a*b*Real.cos g:=by
    rw [cos]
    nlinarith only [sq_nonneg (a-b),mul_le_mul_of_nonneg_right ab (sq_nonneg (Real.sin (g/2)))]
  have hprod:=mul_nonneg (by nlinarith only [pow_le_pow_left₀ x0 xu 2] : 0≤4-x^2)
    (by nlinarith only [pow_le_pow_left₀ y0 yu 2] : 0≤4-y^2)
  have hi : x^2+y^2-2*x*y*Real.cos θ≤DiskCovering.N30.Lower.B18.Fans.Four.B18Actual.FourFanPrice.curve (Real.cos θ) (x*y):=by
    dsimp only [DiskCovering.N30.Lower.B18.Fans.Four.B18Actual.FourFanPrice.curve];nlinarith only [hprod]
  have h:=DiskCovering.N30.Lower.B18.Fans.Four.B18Actual.FourFanPrice.scalar t valid g0 gu t0 tu z0 z4 (chordLo.trans (chord.le.trans hi))
  have sg:=Real.sin_nonneg_of_nonneg_of_le_pi g0 (by linarith only [gu,Real.pi_gt_three])
  have stronger:=mul_le_mul_of_nonneg_right ab sg
  dsimp only [m] at stronger
  nlinarith only [h,stronger]

theorem components {u v : Point} {p θ : ℝ}
    (first : u=polarPoint (length u) p) (last : v=polarPoint (length v) (p+θ)) :
    dot u v=length u*length v*Real.cos θ ∧ cross u v=length u*length v*Real.sin θ:=by
  constructor
  · calc
      dot u v=dot (polarPoint (length u) p) (polarPoint (length v) (p+θ)):=congrArg₂ dot first last
      _=_:=by rw [dot_polarPoint,add_sub_cancel_left]
  · calc
      cross u v=cross (polarPoint (length u) p) (polarPoint (length v) (p+θ)):=congrArg₂ cross first last
      _=_:=by rw [cross_polar,add_sub_cancel_left]

/-- The real lift at the shell may exceed pi. Its endpoint phase, rather
than an unsigned endpoint angle, preserves the correct orientation. -/
theorem physical (t : Classification.B17Profile.Switch.SeventeenProfile.Tariff) (valid : DiskCovering.N30.Lower.B18.Fans.Four.B18Actual.FourFanPrice.Valid t) {n : ℕ} (D : RadialStrictVoronoiCover n radius) {i j : Fin D.B}
    (S : Point) {θ p : ℝ}
    (first : let u:=vsub (D.center (O D i)) S; u=polarPoint (length u) p)
    (last : let v:=vsub (D.center (O D j)) S; v=polarPoint (length v) (p+θ))
    (leg₁ : length (vsub (D.center (O D i)) S)≤2*upperRadius)
    (leg₂ : length (vsub (D.center (O D j)) S)≤2*upperRadius)
    (t0 : 0≤θ) (tu : θ≤2*Real.pi)
    (g0 : 0≤DiskCovering.Geometry.Basic.SignedAngle.value (D.center (O D i)) (D.center (O D j)))
    (gu : DiskCovering.Geometry.Basic.SignedAngle.value (D.center (O D i)) (D.center (O D j))≤1.76) :
    let A:=D.center (O D i)
    let C:=D.center (O D j)
    (t.m:ℝ)*DiskCovering.Geometry.Basic.SignedAngle.value A C-t.b≤(cross A C-orient S A C)/(2*upperRadius^2)-(t.angle:ℝ)*θ:=by
  let A:=D.center (O D i)
  let C:=D.center (O D j)
  let u:=vsub A S
  let v:=vsub C S
  let g:=DiskCovering.Geometry.Basic.SignedAngle.value A C
  let U:=upperRadius
  have U0 : 0<U:=by norm_num [U,upperRadius,upperRadiusQ]
  have U1 : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)=1/U:=by norm_num [U,Classification.B17Profile.Switch.SeventeenProfile.q,upperRadius,upperRadiusQ]
  have floor (z : Fin D.B) : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1≤length (D.center (O D z))/U:=by
    rw [U1,le_div_iff₀ U0,show (1/U-1)*U=1-U by field_simp [U0.ne']]
    exact (sub_le_sub_left (D.rho_lt.trans radius_lt_upperRadius).le 1).trans
      (boundary_center_far D.covering (D.boundary.owner_boundary z))
  have stars : dot u v=length u*length v*Real.cos θ ∧ cross u v=length u*length v*Real.sin θ:=
    components first last
  have same : sqDist A C=sqDist u v:=by dsimp [u,v,sqDist,vsub];ring
  have laws : (length A/U)^2+(length C/U)^2-2*(length A/U)*(length C/U)*Real.cos g=
      (length u/U)^2+(length v/U)^2-2*(length u/U)*(length v/U)*Real.cos θ:=by
    field_simp [U0.ne']
    simp only [sqDist_eq,←length_sq,DiskCovering.Geometry.Basic.SignedAngle.gram_value A C,stars.1] at same
    dsimp only [g]
    nlinarith only [same]
  have h:=cosine_laws t valid (floor i) (floor j) (div_nonneg (length_nonneg u) U0.le)
    (div_nonneg (length_nonneg v) U0.le) ((div_le_iff₀ U0).mpr leg₁) ((div_le_iff₀ U0).mpr leg₂)
    g0 gu t0 tu laws
  change (t.m:ℝ)*g-t.b≤(cross A C-cross u v)/(2*U^2)-(t.angle:ℝ)*θ
  rw [DiskCovering.Geometry.Basic.SignedAngle.cross_value,stars.2]
  dsimp only [g] at *
  convert h using 1; field_simp [U0.ne']; ring

end
end DiskCovering.N30.Lower.B18.Fans.Four.B18Actual.FourFanEnds

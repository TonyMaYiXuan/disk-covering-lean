module

public import DiskCovering.N30.Lower.B18.K10.Ears.Chord
public import DiskCovering.N30.Lower.Classification.B17Profile.Annulus

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellAcute
open DiskCovering.Geometry.Basic (dot length length_nonneg length_sq sqNorm vsub)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile
open B16.StarFaceGeometry B16.StarAngleSupport DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.Basic.VectorAngle
noncomputable section

private theorem product {s : ℝ} (h : s∈Set.Ioo 0 Real.pi) :
    Real.tan ((Real.pi-s)/2)*Real.sin s=1+Real.cos s:=by
  have positive:=Real.sin_pos_of_pos_of_lt_pi (by linarith only [h.1] : 0<s/2)
    (by linarith only [h.2,Real.pi_pos] : s/2<Real.pi)
  rw [show (Real.pi-s)/2=Real.pi/2-s/2 by ring,Real.tan_pi_div_two_sub,Real.tan_eq_sin_div_cos,
    inv_div,show Real.sin s=2*Real.sin (s/2)*Real.cos (s/2) by
      convert Real.sin_two_mul (s/2) using 1; ring_nf,
    show Real.cos s=2*(Real.cos (s/2))^2-1 by convert Real.cos_two_mul (s/2) using 1; ring_nf]
  field_simp [positive.ne']; ring

/-- At the actual apex the two side lengths control the sign of the
priced derivative on the entire subinterval from the acute endpoint. -/
theorem bound {d t p v : ℝ} (h : 0<d) (range : t∈Set.Ioo 0 Real.pi)
    (chord : d≤Real.sin t) (area : v*Real.sin t≤d^2*(1+Real.cos t))
    (positive : 0≤p) (ray : 2*p*(Real.sin (t/2))^2≤d^2) :
    v+p*t≤Ears.B18Actual.TenEarChord.fee p (Real.arcsin d):=by
  let a:=Real.arcsin d
  have da:=chord.trans (Real.sin_le_one _)
  have a0 : 0<a:=Real.arcsin_pos.mpr h
  have small : a≤Real.pi/2:=Real.arcsin_le_pi_div_two _
  have ha_t : a≤t:=by
    by_cases t0:t≤Real.pi/2
    · exact (Real.arcsin_le_iff_le_sin ⟨by linarith,da⟩
        ⟨by linarith only [range.1,Real.pi_pos],t0⟩).mpr chord
    · linarith
  have pos {z : ℝ} (hz:z∈Set.Icc a t) : 0<Real.cos ((Real.pi-z)/2):=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [hz.2,range.2,Real.pi_pos],
      by linarith only [a0,hz.1]⟩
  have derivative {z : ℝ} (hz:z∈Set.Icc a t) :
      HasDerivAt (pricedApex d p) (p-(d^2/2)/(Real.cos ((Real.pi-z)/2))^2) z:=by
    have inner : HasDerivAt (fun u : ℝ=>(Real.pi-u)/2) ((0-1)/2) z:=
      ((hasDerivAt_const z Real.pi).sub (hasDerivAt_id z)).div_const 2
    have H:=(((Real.hasDerivAt_tan (pos hz).ne').comp z inner).const_mul (d^2)).add
      ((hasDerivAt_id z).const_mul p)
    convert H using 1 <;> first | rfl | ring
  have falls : AntitoneOn (pricedApex d p) (Set.Icc a t):=by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro z hz;exact (derivative hz).continuousAt.continuousWithinAt
    · intro z hz;exact (derivative (interior_subset hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      have hI:=interior_subset hz
      rw [(derivative hI).deriv]
      apply sub_nonpos.mpr
      apply (le_div_iff₀ (sq_pos_of_pos (pos hI))).mpr
      rw [show (Real.pi-z)/2=Real.pi/2-z/2 by ring,Real.cos_pi_div_two_sub]
      have mono:=Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith only [hI.1,a0,Real.pi_pos] : -(Real.pi/2)≤z/2)
        (by linarith only [range.2] : t/2≤Real.pi/2) (by linarith only [hI.2])
      have zn:=Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [a0,hI.1] : 0≤z/2)
        (by linarith only [hI.2,range.2,Real.pi_pos] : z/2≤Real.pi)
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zn mono 2) positive,ray]
  have first : v+p*t≤pricedApex d p t:=by
    have hv : v≤d^2*Real.tan ((Real.pi-t)/2):=by
      apply (mul_le_mul_iff_left₀ (Real.sin_pos_of_pos_of_lt_pi range.1 range.2)).mp
      simpa only [mul_assoc,product range] using area
    dsimp only [pricedApex]; linarith only [hv]
  have ac:=product (show a∈Set.Ioo 0 Real.pi from ⟨a0,by linarith only [small,Real.pi_pos]⟩)
  have sin_a : Real.sin a=d:=Real.sin_arcsin (by linarith) da
  have endpt : pricedApex d p a=Ears.B18Actual.TenEarChord.fee p a:=by
    dsimp only [pricedApex,Ears.B18Actual.TenEarChord.fee,faceSupport]
    rw [sin_a] at ac ⊢
    linear_combination d*ac
  exact first.trans ((falls (Set.left_mem_Icc.mpr ha_t) (Set.right_mem_Icc.mpr ha_t) ha_t).trans_eq endpt)

theorem legs (A B S : Point) (U : ℝ) (pos : 0<U) {k : ℝ} (k0 : 0≤k)
    (left : k*U≤length (vsub A S)) (right : k*U≤length (vsub B S)) :
    k^2*(Real.sin (angle (vsub A S) (vsub B S)/2))^2≤(length (vsub A B)/(2*U))^2:=by
  set x:=length (vsub A S)
  set y:=length (vsub B S)
  set t:=angle (vsub A S) (vsub B S)
  have g:=gram (vsub A S) (vsub B S)
  change dot (vsub A S) (vsub B S)=x*y*Real.cos t at g
  have basic : (length (vsub A B))^2=x^2+y^2-2*dot (vsub A S) (vsub B S):=by
    dsimp only [x,y];rw [length_sq,length_sq,length_sq];dsimp [sqNorm,dot,vsub];ring
  have ct : Real.cos t=1-2*(Real.sin (t/2))^2:=by
    have c:=Real.cos_two_mul (t/2);rw [show 2*(t/2)=t by ring] at c
    nlinarith only [c,Real.sin_sq_add_cos_sq (t/2)]
  rw [g,ct] at basic
  have m:=mul_le_mul left right (mul_nonneg k0 pos.le) (length_nonneg _)
  have w:=mul_le_mul_of_nonneg_right m (sq_nonneg (Real.sin (t/2)))
  rw [div_pow]
  apply (le_div_iff₀ (sq_pos_of_pos (by positivity : 0<2*U))).mpr
  nlinarith only [w,basic,sq_nonneg (x-y)]

/-- This form directly charges the original triangle and its original shell
angle. The true lower length is required for each of its two incident rays. -/
theorem face {n : Nat} {c : Fin n→Point} {r U : ℝ} (D : DiskCovering.Geometry.Radial.RadialNormalization.NormalizedCover c r)
    {z : Fin n} (g : IncidentFace c z) (U0 : 0<U) (scale : r≤U) (p k : ℝ)
    (p0 : 0≤p) (k0 : 0≤k) (steep : 2*p≤k^2)
    (legs0 : ∀i : Fin 2,k*U≤length (vsub (c (other g i)) (c z))) :
    area g.val U+p*faceAngle g≤Ears.B18Actual.TenEarChord.fee p (Real.arcsin (oppositeLength g/(2*U))):=by
  obtain ⟨d,t,s,h⟩:=chord_inputs D U0 scale g
  apply bound d t s h p0
  exact (mul_le_mul_of_nonneg_right steep (sq_nonneg _)).trans (legs _ _ _ U U0 k0 (legs0 0) (legs0 1))

end
end DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellAcute

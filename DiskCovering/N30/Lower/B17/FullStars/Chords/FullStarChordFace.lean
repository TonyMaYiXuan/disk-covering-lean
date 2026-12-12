module

public import DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordCondition
public import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFace

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordFace
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length sqDist_pos)
open Set hiding pi
open DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordCondition DiskCovering.N30.Lower.B17.FullStars.FullStarSineRatio Real
open B16.StarFaceGeometry B18.K9.Shell.Ears.TwoEars.Fan B18.TwoEars.Fan DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.Basic.VectorAngle
noncomputable section
local notation "pi" => Real.pi

def profile (w A B C k l r t h:ℝ):ℝ:=
  Faces.FullFace.part w A (4*k) (pi-h)+Faces.FullFace.part w B (4*l) (t*h)+Faces.FullFace.part w C (4*r) ((1-t)*h)

private theorem area_id (t h:ℝ):
    cos (|2*t-1| * h)-cos h=2*sin (t*h)*sin ((1-t)*h):=by
  have absCos:cos (|2*t-1| * h)=cos ((2*t-1)*h):=by
    rcases le_total 0 (2*t-1) with pos|neg
    · rw [abs_of_nonneg pos]
    · rw [abs_of_nonpos neg,neg_mul,cos_neg]
  rw [absCos,show (2*t-1)*h=t*h-(1-t)*h by ring,cos_sub]
  conv_lhs => rhs;rw [show h=t*h+(1-t)*h by ring,cos_add]
  ring

private theorem shape_identity {t h d:ℝ} (sh:sin h≠0) (w A B C k l r:ℝ) :
    value t d w l r (B*t+C*(1-t)-A) (A*pi+4*k*d^2) h=
    (d/sin h)^2*(w*(2*sin h*sin (t*h)*sin ((1-t)*h)))+
      4*l*(d/sin h)^2*sin (t*h)^2+4*r*(d/sin h)^2*sin ((1-t)*h)^2+
      A*(pi-h)+B*(t*h)+C*((1-t)*h)+4*k*d^2:=by
  unfold value capArea ratio
  rw [area_id]
  field_simp [sh]
  ring

private theorem saturated {t h d:ℝ} (sh:sin h=d) (hd:0<d) (w A B C k l r:ℝ):
    value t d w l r (B*t+C*(1-t)-A) (A*pi+4*k*d^2) h=profile w A B C k l r t h:=by
  rw [shape_identity (sh.trans_ne hd.ne') w A B C k l r,sh,div_self hd.ne']
  have det:=B18.K9.Shell.Ears.NinePath.Ring.determinant (x:=pi-h) (y:=t*h) (z:=(1-t)*h) (by ring)
  rw [sin_pi_sub,sh] at det
  unfold profile Faces.FullFace.part
  simp only [Real.cos_two_mul_eq_one_sub,Real.sin_pi_sub,sh,one_pow,one_mul]
  linear_combination w*det

private theorem interval {d h:ℝ} (hd:0<d) (hh:h∈Ioo 0 pi) (small:d≤sin h):
    let a:=arcsin d
    a∈Ioo 0 pi ∧ pi-a∈Ioo 0 pi ∧ h∈Icc a (pi-a) ∧ sin a=d :=by
  let a:=arcsin d
  have lo:0<a:=arcsin_pos.mpr hd
  have hi:a≤pi/2:=arcsin_le_pi_div_two _
  have d1:=small.trans (sin_le_one _)
  have cut {x:ℝ} (hx:x∈Ioo 0 pi) (s:d≤sin x):a≤x:=by
    by_cases h:x≤pi/2
    · exact (arcsin_le_iff_le_sin ⟨by linarith,d1⟩ ⟨by linarith [hx.1,pi_pos],h⟩).mpr s
    · linarith
  have c:=cut (x:=pi-h) ⟨by linarith [hh.2],by linarith only [hh.1]⟩ (by rwa [sin_pi_sub])
  exact ⟨⟨lo,by linarith [pi_pos]⟩,⟨by linarith [pi_pos],by linarith⟩,
    ⟨cut hh small,by linarith⟩,sin_arcsin (by linarith) d1⟩

/-- Each original positive-area triangle is bounded at the two complementary arcs of its
own opposite chord. Its same base-angle ratio applies at both supported endpoints. -/
theorem physical {n:ℕ} {b:ℝ} (D:RadialStrictVoronoiCover n b) (hU:D.rho<upperRadius)
    (f:D.Face) {s x y:Fin D.m} (sf:s∈f.val) (xf:x∈f.val) (yf:y∈f.val) (sx:s≠x) (sy:s≠y) (xy:x≠y)
    (w A B C k l r:ℝ) (hw:0≤w) (hl:0≤l) (hr:0≤r):
    let d:=length (DiskCovering.Geometry.Basic.vsub (D.center y) (D.center x))/(2*upperRadius)
    ∃t:ℝ,t∈Icc 0 1 ∧
      w*area f upperRadius+A*angleAt s f+B*angleAt x f+C*angleAt y f+
        k*B18.TwoEars.Fan.Zero.sideSq D y x+l*B18.TwoEars.Fan.Zero.sideSq D s y+r*B18.TwoEars.Fan.Zero.sideSq D x s≤
      max (profile w A B C k l r t (arcsin d)) (profile w A B C k l r t (pi-arcsin d)):=by
  let d:=length (DiskCovering.Geometry.Basic.vsub (D.center y) (D.center x))/(2*upperRadius)
  let h:=pi-angleAt s f
  have apr:angleAt s f∈Ioo 0 pi:=by
    rw [angleAt,dite_eq_left sf]
    exact angle_pos_lt_pi_of_cross_ne (face_cross_ne D.normalizedCover (⟨f,sf⟩:IncidentFace D.center s))
  have ph:h∈Ioo 0 pi:=⟨by dsimp only [h];linarith only [apr.2],by dsimp only [h];linarith only [apr.1]⟩
  have sh:=sin_pos_of_pos_of_lt_pi ph.1 ph.2
  obtain ⟨R,R0,R1,total,area,ss,sy',xs⟩:=B18.TwoEars.Fan.Zero.circle_data D hU f sf xf yf sx sy xy
  have len:0<length (DiskCovering.Geometry.Basic.vsub (D.center y) (D.center x)):=by
    apply Real.sqrt_pos.mpr
    exact sqDist_pos (fun e=>xy (D.normalizedCover.distinct e).symm)
  have U0:0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have dp:0<d:=div_pos len (mul_pos (by norm_num) U0)
  have base:B18.TwoEars.Fan.Zero.sideSq D y x=4*d^2:=by dsimp [B18.TwoEars.Fan.Zero.sideSq,d];ring
  have hs:sin h=sin (angleAt s f):=sin_pi_sub _
  have ds:d=R*sin h:=by
    have eq:d^2=(R*sin h)^2:=by rw [hs];nlinarith only [ss,base]
    exact (sq_eq_sq₀ dp.le (mul_nonneg R0 sh.le)).mp eq
  have hx:=angle_domain xf;have hy:=angle_domain yf
  let t:=angleAt x f/h
  have t0:0≤t:=div_nonneg hx.1 ph.1.le
  have t1:t≤1:=(div_le_one ph.1).mpr (by dsimp only [h];linarith only [total,hy.1])
  have et:t*h=angleAt x f:=div_mul_cancel₀ _ ph.1.ne'
  have ey:(1-t)*h=angleAt y f:=by dsimp only [h] at et ⊢;linarith only [total,et]
  obtain ⟨lo,hi,I,root⟩:=interval dp ph (by rw [ds];exact mul_le_of_le_one_left sh.le R1)
  have top:=endpoints (u:=t) (d:=d) (slope:=B*t+C*(1-t)-A) (offset:=A*pi+4*k*d^2)
    ⟨t0,t1⟩ hw hl hr lo hi I
  rw [saturated root dp,saturated (sin_pi_sub (arcsin d) |>.trans root) dp,
    shape_identity sh.ne',show d/sin h=R by rw [ds,mul_div_cancel_right₀ _ sh.ne'],et,ey,hs] at top
  refine ⟨t,⟨t0,t1⟩,?_⟩
  rw [area,base,sy',xs]
  dsimp only [h] at top
  linarith only [top]

end
end DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordFace

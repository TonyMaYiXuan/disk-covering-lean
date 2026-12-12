module

public import DiskCovering.N30.Lower.Classification.B17Profile.Angles
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile
open DiskCovering.Geometry.Basic (sqDist_pos)
open DiskCovering.Geometry.Rod (orient)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.Basic.VectorAngle
noncomputable section

def chordCapacity (p d : ℝ) : ℝ :=
  max (d*(1+Real.sqrt (1-d^2))+p*Real.arcsin d)
    (d*(1-Real.sqrt (1-d^2))+p*(Real.pi-Real.arcsin d))

def pricedApex (d p x : ℝ) := d^2*Real.tan ((Real.pi-x)/2)+p*x

private theorem apex_convex (d p : ℝ) :
    ConvexOn ℝ (Set.Ioo 0 Real.pi) (pricedApex d p) := by
  let c (t : ℝ) := Real.cos ((Real.pi-t)/2)
  have pos (t : ℝ) (ht : t∈Set.Ioo 0 Real.pi) : 0<c t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.2,Real.pi_pos],by linarith [ht.1]⟩
  have hd (t : ℝ) (ht : t∈Set.Ioo 0 Real.pi) :
      HasDerivAt (pricedApex d p) (p-(d^2/2)/(c t)^2) t := by
    have inner : HasDerivAt (fun u : ℝ => (Real.pi-u)/2) ((0-1)/2) t :=
      ((hasDerivAt_const t Real.pi).sub (hasDerivAt_id t)).div_const 2
    have h:=(((Real.hasDerivAt_tan (pos t ht).ne').comp t inner).const_mul (d^2)).add
      ((hasDerivAt_id t).const_mul p)
    convert h using 1 <;> first | rfl | (dsimp only [c]; ring)
  apply MonotoneOn.convexOn_of_deriv (convex_Ioo 0 Real.pi)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    have hx':=interior_subset hx
    have hy':=interior_subset hy
    rw [(hd x hx').deriv,(hd y hy').deriv]
    apply sub_le_sub_left
    apply div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (pos x hx'))
    exact pow_le_pow_left₀ (pos x hx').le (Real.cos_le_cos_of_nonneg_of_le_pi
      (by linarith [hy'.2]) (by linarith [hx'.1,Real.pi_pos]) (by linarith)) 2

private theorem half_tan {x : ℝ} (hx : x∈Set.Ioo 0 Real.pi) :
    Real.tan ((Real.pi-x)/2)*Real.sin x=1+Real.cos x := by
  have hs : 0<Real.sin (x/2):=Real.sin_pos_of_pos_of_lt_pi
    (by linarith [hx.1]) (by linarith [hx.2,Real.pi_pos])
  rw [show (Real.pi-x)/2=Real.pi/2-x/2 by ring,Real.tan_pi_div_two_sub,Real.tan_eq_sin_div_cos,
    inv_div,show Real.sin x=2*Real.sin (x/2)*Real.cos (x/2) by
      convert Real.sin_two_mul (x/2) using 1; ring_nf,
    show Real.cos x=2*Real.cos (x/2)^2-1 by
      convert Real.cos_two_mul (x/2) using 1; ring_nf]
  field_simp [hs.ne']; ring

private theorem apex_bound {d x v : ℝ} (p : ℝ) (hd : 0<d)
    (hx : x∈Set.Ioo 0 Real.pi) (hs : d≤Real.sin x)
    (hv : v*Real.sin x≤d^2*(1+Real.cos x)) :
    v+p*x≤chordCapacity p d := by
  let a:=Real.arcsin d
  have d1:=hs.trans (Real.sin_le_one _)
  have ha : 0<a:=Real.arcsin_pos.mpr hd
  have hb : a≤Real.pi/2:=Real.arcsin_le_pi_div_two _
  have ap : a∈Set.Ioo 0 Real.pi:=⟨ha,by linarith [Real.pi_pos]⟩
  have cp : Real.pi-a∈Set.Ioo 0 Real.pi:=⟨by linarith [Real.pi_pos],by linarith⟩
  have s (t : ℝ) (ht : t∈Set.Ioo 0 Real.pi) (he : d≤Real.sin t) : a≤t := by
    by_cases h : t≤Real.pi/2
    · exact (Real.arcsin_le_iff_le_sin ⟨by linarith,d1⟩ ⟨by linarith [ht.1,Real.pi_pos],h⟩).mpr he
    · linarith
  have hL:=s x hx hs
  have hH:=s (Real.pi-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩ (by rwa [Real.sin_pi_sub])
  have bounds:=(apex_convex d p).le_max_of_mem_Icc ap cp (show x∈Set.Icc a (Real.pi-a) from ⟨hL,by linarith⟩)
  have sina : Real.sin a=d:=Real.sin_arcsin (by linarith) d1
  have cosa : Real.cos a=Real.sqrt (1-d^2):=Real.cos_arcsin d
  have ac:=half_tan ap
  have bc:=half_tan cp
  rw [sina,cosa] at ac
  rw [Real.sin_pi_sub,Real.cos_pi_sub,sina,cosa] at bc
  have lo : pricedApex d p a=d*(1+Real.sqrt (1-d^2))+p*a := by
    unfold pricedApex
    linear_combination d*ac
  have hi : pricedApex d p (Real.pi-a)=d*(1-Real.sqrt (1-d^2))+p*(Real.pi-a) := by
    unfold pricedApex
    linear_combination d*bc
  rw [lo,hi] at bounds
  apply LE.le.trans _ bounds
  unfold pricedApex
  gcongr
  apply (mul_le_mul_iff_left₀ (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)).mp
  simpa only [mul_assoc,half_tan hx] using hv

/-- The same original chord, angle, and circumradius give both geometric
constraints used by the endpoint capacity arguments. -/
theorem chord_inputs {n : ℕ} {c : Fin n→Point} {r U : ℝ} (h : DiskCovering.Geometry.Radial.RadialNormalization.NormalizedCover c r)
    (hU : 0<U) (hrU : r≤U) {z : Fin n} (f : IncidentFace c z) :
    let d:=oppositeLength f/(2*U)
    0<d ∧ faceAngle f∈Set.Ioo 0 Real.pi ∧ d≤Real.sin (faceAngle f) ∧
      area f.val U*Real.sin (faceAngle f)≤d^2*(1+Real.cos (faceAngle f)):=by
  let d:=oppositeLength f/(2*U)
  let x:=faceAngle f
  let R:=faceRadius f
  have hR:=radius_bound h f
  have hpos : 0<oppositeLength f:=Real.sqrt_pos.mpr
    (sqDist_pos (fun eq => other_distinct f (h.distinct eq)))
  have hd : 0<d:=div_pos hpos (by positivity)
  have hx : x∈Set.Ioo 0 Real.pi:=angle_pos_lt_pi_of_cross_ne (face_cross_ne h f)
  have s:=chord_ratio_le_sine h hU hrU f
  have opp:=opposite_sine h f
  change oppositeLength f=2*R*Real.sin x at opp
  have Rpos : 0<R := by
    by_contra! hn
    have zero : R=0:=le_antisymm hn hR.1
    rw [zero] at opp
    linarith only [opp,hpos]
  have dEq : d*U=R*Real.sin x := by
    dsimp only [d]
    rw [opp]
    field_simp [hU.ne']
  obtain ⟨ep,ea,eb⟩:=face_equidistances h f
  have bound:=circle_area (r:=R) Rpos Rpos.le (le_refl R) ep ea eb (face_cross_ne h f)
  let Z:=|orient (c z) (c (other f 0)) (c (other f 1))|
  change Z/(2*R^2)≤Real.sin x*(1+Real.cos x) at bound
  have B:=(div_le_iff₀ (by positivity : 0<2*R^2)).mp bound
  refine ⟨hd,hx,s,?_⟩
  rw [named_area f.property (other_mem f 0) (other_mem f 1) (other_ne f 0).symm
    (other_ne f 1).symm (other_distinct f)]
  change (Z/(2*U^2))*Real.sin x≤d^2*(1+Real.cos x)
  rw [div_mul_eq_mul_div₀]
  apply (div_le_iff₀ (by positivity : 0<2*U^2)).mpr
  have S:=mul_le_mul_of_nonneg_right B (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).le
  have e:=congrArg (fun t : ℝ => t^2) dEq
  linear_combination S - 2*(1+Real.cos x)*e

/-- Joint area and opposite-angle capacity of a single original face, at
any real price and with its original circumcenter. Both endpoint angles occur
in the bound. The normalization may use any positive upper bound on radius. -/
theorem chord_capacity {n : ℕ} {c : Fin n→Point} {r U : ℝ} (h : DiskCovering.Geometry.Radial.RadialNormalization.NormalizedCover c r)
    (hU : 0<U) (hrU : r≤U) {z : Fin n} (f : IncidentFace c z) (p : ℝ) :
    area f.val U + p*faceAngle f ≤ chordCapacity p (oppositeLength f/(2*U)) := by
  obtain ⟨hd,hx,hs,hv⟩:=chord_inputs h hU hrU f
  exact apex_bound p hd hx hs hv

/-- If the priced original corner is nonacute, the left endpoint of the
convex angle interval is pi/2. -/
theorem nonacute_chord_capacity {n : ℕ} {c : Fin n→Point} {r U : ℝ} (h : DiskCovering.Geometry.Radial.RadialNormalization.NormalizedCover c r)
    (hU : 0<U) (hrU : r≤U) {z : Fin n} (f : IncidentFace c z) (p : ℝ) (obtuse : Real.pi/2≤faceAngle f) :
    let d:=oppositeLength f/(2*U)
    area f.val U+p*faceAngle f≤max (d^2+p*(Real.pi/2))
      (d*(1-Real.sqrt (1-d^2))+p*(Real.pi-Real.arcsin d)):=by
  let d:=oppositeLength f/(2*U)
  let x:=faceAngle f
  let a:=Real.arcsin d
  obtain ⟨hd,hx,hs,hv⟩:=chord_inputs h hU hrU f
  have d1 : d≤1:=hs.trans (Real.sin_le_one _)
  have ha : 0<a:=Real.arcsin_pos.mpr hd
  have hb : a≤Real.pi/2:=Real.arcsin_le_pi_div_two _
  have cp : Real.pi-a∈Set.Ioo 0 Real.pi:=⟨by linarith only [hb,Real.pi_pos],by linarith only [ha]⟩
  have sL : Real.pi-x∈Set.Icc (-(Real.pi/2)) (Real.pi/2):=⟨by linarith only [hx.2,Real.pi_pos],by linarith only [obtuse]⟩
  have a0 : a≤Real.pi-x:=(Real.arcsin_le_iff_le_sin ⟨by linarith only [hd],d1⟩ sL).mpr (by simpa only [Real.sin_pi_sub] using hs)
  have bounds:=(apex_convex d p).le_max_of_mem_Icc
    (show Real.pi/2∈Set.Ioo 0 Real.pi from ⟨by linarith only [Real.pi_pos],by linarith only [Real.pi_pos]⟩)
    cp (show x∈Set.Icc (Real.pi/2) (Real.pi-a) from ⟨obtuse,by linarith only [a0]⟩)
  have lo : pricedApex d p (Real.pi/2)=d^2+p*(Real.pi/2):=by
    simp only [pricedApex,show (Real.pi-Real.pi/2)/2=Real.pi/4 by ring,Real.tan_pi_div_four,mul_one]
  have bc:=half_tan cp
  rw [Real.sin_pi_sub,Real.cos_pi_sub,show Real.sin a=d from Real.sin_arcsin (by linarith only [hd]) d1,
    show Real.cos a=Real.sqrt (1-d^2) from Real.cos_arcsin d] at bc
  have hi : pricedApex d p (Real.pi-a)=d*(1-Real.sqrt (1-d^2))+p*(Real.pi-a):=by
    unfold pricedApex
    linear_combination d*bc
  rw [lo,hi] at bounds
  apply LE.le.trans _ bounds
  unfold pricedApex
  gcongr
  apply (mul_le_mul_iff_left₀ (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)).mp
  simpa only [d,x,mul_assoc,half_tan hx] using hv

end
end DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile

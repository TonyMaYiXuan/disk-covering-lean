module

public import DiskCovering.N30.Lower.Classification.B17Profile.Switch.Domain

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.Switch.SeventeenProfile
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (Rotation cross dot length length_nonneg sqDist_pos sqNorm sqNorm_scale vsmul vsub)
open DiskCovering.Geometry.Circle (sqDist_scale)

open DiskCovering.Geometry.UnitDiskVoronoi
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

/-- The source boundary switch determines the chord axis, the common
radial wall, both inclination angles and the signed area simultaneously. -/
theorem located_pair (i : Fin D.B) (hU : D.rho<upperRadius) :
    let a:=D.center (D.boundary.owner i)
    let b:=D.center (D.boundary.owner (D.boundary.next i))
    ∃ S : Domain (length (vsub b a)/(2*upperRadius)) (DiskCovering.Geometry.Basic.SignedAngle.value a b)
      (cross a b/(2*upperRadius^2)),
      S.floorRadius≤(q:ℝ)^2*sqNorm a ∧ S.floorRadius≤(q:ℝ)^2*sqNorm b ∧
      ((S.floorRadius=(q:ℝ)^2*sqNorm a ∧ S.peakRadius=(q:ℝ)^2*sqNorm b) ∨
       (S.floorRadius=(q:ℝ)^2*sqNorm b ∧ S.peakRadius=(q:ℝ)^2*sqNorm a)) := by
  let a:=D.center (D.boundary.owner i)
  let b:=D.center (D.boundary.owner (D.boundary.next i))
  let s:=D.boundary.switch i
  let v:=vsub b a
  let g:=DiskCovering.Geometry.Basic.SignedAngle.value a b
  let ℓ:=length v
  let d:=ℓ/(2*upperRadius)
  have q0 : 0<(q:ℝ):=by norm_num [q,upperRadiusQ]
  have U0 : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have qi : (q:ℝ)=1/upperRadius:=by norm_num [q,upperRadius,upperRadiusQ]
  have positive : 0<cross a b:=DiskCovering.N30.Lower.Classification.OwnerEdgeGeometry.owner_gap_positive D i
  have val : 0<sqNorm v := by
    apply sqDist_pos
    intro e
    have eq : b=a:=e
    rw [eq] at positive
    dsimp only [cross] at positive
    linarith only [positive]
  have len : 0<ℓ:=Real.sqrt_pos.mpr val
  have dp : 0<d:=div_pos len (by positivity)
  let rot:=DiskCovering.Geometry.Basic.Rotation.align v val
  let T:=fun u => vsmul (q:ℝ) (rot.apply u)
  have nrm (p : Point) : sqNorm (T p)=(q:ℝ)^2*sqNorm p:=by rw [sqNorm_scale,rot.sqNorm_apply]
  have dst (p t : Point) : sqDist (T p) (T t)=(q:ℝ)^2*sqDist p t:=by rw [sqDist_scale,rot.sqDist_apply]
  have det (p t : Point) : cross (T p) (T t)=(q:ℝ)^2*cross p t:=by
    rw [←DiskCovering.Geometry.Basic.SignedAngle.rotation_cross rot p t]
    dsimp only [T,vsmul,cross]; ring
  have gram (p t : Point) : dot (T p) (T t)=(q:ℝ)^2*dot p t:=by
    rw [←DiskCovering.Geometry.Basic.SignedAngle.rotation_dot rot p t]
    dsimp only [T,vsmul,dot]; ring
  have axis : T v=((q:ℝ)*ℓ,0):=by
    dsimp only [T]
    rw [DiskCovering.Geometry.Basic.Rotation.align_axis]
    simp only [vsmul,mul_zero,ℓ,length]
  have diff : vsub (T b) (T a)=T v:=by
    ext <;> dsimp only [T,v,vsmul,vsub,DiskCovering.Geometry.Basic.Rotation.apply] <;> ring
  have two : (q:ℝ)*ℓ=2*d:=by rw [qi]; dsimp only [d]; ring
  have dv:=diff.trans axis
  have dx:=congrArg Prod.fst dv
  have dy:=congrArg Prod.snd dv
  change (T b).1-(T a).1=(q:ℝ)*ℓ at dx
  change (T b).2-(T a).2=0 at dy
  have sr : sqDist s a≤D.rho^2:=(D.anchor_rods i).2
  have scale_rod : sqDist (T s) (T a)≤1:=by
    rw [dst,qi]
    have H:=sr.trans (pow_le_pow_left₀ D.radius_nonneg hU.le 2)
    have p:=mul_le_mul_of_nonneg_left H (sq_nonneg (1/upperRadius))
    convert p using 1; field_simp [U0.ne']
  have eqd : sqDist (T s) (T a)=sqDist (T s) (T b):=by
    rw [dst,dst,D.boundary.switch_equidistant i]
  have wall (j : Fin D.m) : sqNorm (T (D.center j))+sqDist (T s) (T a)≤(q:ℝ)^2:=by
    rw [nrm,dst,←mul_add]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (show sqNorm (D.center j)+sqDist s a≤1 by linarith only [D.radial_wall j,sr])
      (sq_nonneg (q:ℝ))
  have sy : (T s).2<0:=by
    have H:=mul_neg_of_pos_of_neg (sq_pos_of_pos q0)
      (DiskCovering.Geometry.Radial.BoundaryFaceOrientation.switch_cross_negative D.boundary D.normalizedCover D.rho_half i)
    change (q:ℝ)^2*cross v s<0 at H
    rw [←det v s,axis] at H
    change (q:ℝ)*ℓ*(T s).2-0*(T s).1<0 at H
    simp only [zero_mul,sub_zero] at H
    exact neg_of_mul_neg_right H (mul_pos q0 len).le
  have sinu:=DiskCovering.Geometry.Basic.SignedAngle.cross_value a b
  have prod : 0<length a*length b:=by
    by_contra! bad
    have z:=le_antisymm bad (mul_nonneg (length_nonneg _) (length_nonneg _))
    rw [sinu,z,zero_mul] at positive
    exact lt_irrefl _ positive
  have gr:=DiskCovering.N30.Lower.Classification.OwnerEdgeGeometry.edge_bounds D hU i
  have dom:=located_pair_axis (T a) (T b) (T s) g ((q:ℝ)^2*(length a*length b)) d
    (dx.trans two) (sub_eq_zero.mp dy) dp (wall _) (wall _) scale_rod eqd
    (by rw [nrm,D.boundary.switch_unit i,mul_one]) sy
    (by rw [det]; exact mul_pos (sq_pos_of_pos q0) positive) (mul_pos (sq_pos_of_pos q0) prod)
    (by rw [det,sinu]; ring) (by rw [gram,DiskCovering.Geometry.Basic.SignedAngle.gram_value]; ring) ⟨gr.1,gr.2.1⟩
  have eqArea : cross (T a) (T b)/2=cross a b/(2*upperRadius^2):=by rw [det,qi]; ring
  rw [eqArea] at dom
  simp only [nrm] at dom
  exact dom

theorem located (i : Fin D.B) (hU : D.rho<upperRadius) :
    let a:=D.center (D.boundary.owner i)
    let b:=D.center (D.boundary.owner (D.boundary.next i))
    ∃ S : Domain (length (vsub b a)/(2*upperRadius)) (DiskCovering.Geometry.Basic.SignedAngle.value a b)
      (cross a b/(2*upperRadius^2)),
      S.floorRadius≤(q:ℝ)^2*sqNorm a ∧ S.floorRadius≤(q:ℝ)^2*sqNorm b := by
  obtain ⟨S,h,k,_⟩:=located_pair D i hU
  exact ⟨S,h,k⟩

theorem physical (i : Fin D.B) (hU : D.rho<upperRadius) :
    let a:=D.center (D.boundary.owner i)
    let b:=D.center (D.boundary.owner (D.boundary.next i))
    Nonempty (Domain (length (vsub b a)/(2*upperRadius)) (DiskCovering.Geometry.Basic.SignedAngle.value a b)
      (cross a b/(2*upperRadius^2))) := by
  obtain ⟨S,_,_⟩:=located D i hU
  exact ⟨S⟩

end
end DiskCovering.N30.Lower.Classification.B17Profile.Switch.SeventeenProfile

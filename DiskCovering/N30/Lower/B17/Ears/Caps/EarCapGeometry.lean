module

public import DiskCovering.N30.Lower.B17.Ears.Caps.EarCapTariff

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Ears.Caps.EarCapGeometry
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length length_sq vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ThreeEdge Classification.ShortCaps Classification.ShortSeparator
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi B16.StarFaceGeometry Classification.B17Profile.Outer.SeventeenProfile Classification.B17Profile.Switch.SeventeenProfile
open B18.Ears.B18Actual.TwoEars.Fan B18.K9.Shell.Ears.NinePath.Ring DiskCovering.N30.Lower.B17.Ears.Caps.EarCapTariff
open scoped Classical BigOperators
noncomputable section
variable {n:ℕ} (D:RadialStrictVoronoiCover n Root.radius)

theorem radius (i:Fin D.B):Mothers.DoubleEarPrice.radius D i=outerRadius D i:=by
  change (q:ℝ)*length (D.center (O D i))=length (D.center (O D i))/upperRadius
  rw [show (q:ℝ)=1/upperRadius by norm_num [q,upperRadius,upperRadiusQ]];ring

/-- The two endpoint phases are taken at the first and last real switch.
Interior steps each cost at most 11/25 radians. -/
theorem feet {i:Fin D.B} {m:ℕ} (W:Chain D i (path D i m)) (lm:1≤m) (hm:m≤8):
    ∃a b:ℝ,B18.Ears.B18Actual.TwoEars.Fan.Single.Foot (outerRadius D i) a ∧ B18.Ears.B18Actual.TwoEars.Fan.Single.Foot (outerRadius D (path D i m)) b ∧
      DiskCovering.Geometry.Basic.SignedAngle.value (point D i 0) (point D i m)≤a+b+(m-1:Nat)*0.44:=by
  let hU:=D.rho_lt.trans radius_lt_upperRadius
  let g:=fun k:Nat=>DiskCovering.Geometry.Basic.SignedAngle.value (point D i k) (point D i (k+1))
  have next (k:Nat):g k≤0.44:=by
    have h:=(le_abs_self _).trans (switch_angle_budget_sharp D hU (path D i k)).1
    dsimp only [g,point];rw [path_step];linarith only [h]
  obtain ⟨α,β,hg,A0,B0,A,B,C,E⟩:=Classification.ShortCaps.chart D i 0 hU
  have ax:B18.Ears.B18Actual.TwoEars.Fan.Single.Foot (outerRadius D i) |α|:=by
    simpa only [point,path,Function.iterate_zero_apply,outerRadius] using B18.Ears.B18Actual.TwoEars.Fan.Single.foot_of_phase D i α A0 (by linarith only [A]) C
  by_cases mono:m=1
  · subst m
    refine ⟨|α|,|β|,ax,B18.Ears.B18Actual.TwoEars.Fan.Single.foot_of_phase D _ β B0 (by linarith only [B]) E,?_⟩
    rw [hg]
    norm_num
    linarith only [neg_le_abs α,le_abs_self β]
  obtain ⟨t,rfl⟩:∃t,m=t+2:=⟨m-2,by omega⟩
  obtain ⟨γ,δ,hv,_,last,near,far,_,atEnd⟩:=Classification.ShortCaps.chart D i (t+1) hU
  refine ⟨|α|,|δ|,ax,B18.Ears.B18Actual.TwoEars.Fan.Single.foot_of_phase D _ δ last (by linarith only [far]) atEnd,?_⟩
  have total:=Classification.ThreeEdge.turn_sum D W hU (by omega)
  change (∑k∈Finset.range (t+2),g k)=_ at total
  have mid:=Finset.sum_le_sum (s:=Finset.range t) (fun j _=>next (j+1))
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at mid
  rw [Finset.sum_range_succ g (t+1),Finset.sum_range_succ' g t] at total
  change g 0=β-α at hg
  change g (t+1)=δ-γ at hv
  simp only [Nat.add_succ_sub_one,Nat.cast_add,Nat.cast_one]
  linarith only [total,hg,hv,mid,(abs_le.mp B).2,(abs_le.mp near).1,neg_le_abs α,le_abs_self δ]

theorem originalCut (v:Rate) (back:Bool) (isCut:v.triple=true) (slope:0≤v.turn) (ok:check v 47 (region v)=true)
    (i:Fin D.B) (m:Nat) (length:m-1≤v.span) (lo:1≤m) (hi:m≤8) (W:Chain D i (path D i m))
    (f g j:D.Face) (aF:O D i∈f.val) (pF:W.p∈f.val) (pG:W.p∈g.val) (sG:W.s∈g.val)
    (sJ:W.s∈j.val) (bJ:O D (path D i m)∈j.val):
    let A:=D.center (O D i);let B:=D.center (O D (path D i m))
    |cutArea A (D.center W.p) (D.center W.s) B|/upperRadius^2+
      (area f upperRadius+area g upperRadius+area j upperRadius)+(v.turn:ℝ)*DiskCovering.Geometry.Basic.SignedAngle.value A B-
      cross A B/(2*upperRadius^2)+(atStart v back:ℝ)*radial (outerRadius D i)+
      (atEnd v back:ℝ)*radial (outerRadius D (path D i m))≤(v.ceiling:ℝ):=by
  obtain ⟨fit,dist,sq,planes,wedge⟩:=Unmarked.ZeroCutPhysical.originalGeometry D i m lo hi W f g j aF pF pG sG sJ bJ
  simp only [radius D] at fit dist wedge
  obtain ⟨a,b,fa,fb,bound⟩:=feet D W lo hi
  have same:region v=Unmarked.Model.ZeroCutPolar.region:=by simp [region,Unmarked.Model.ZeroCutPolar.region,isCut]
  have max:zmax v=36:=by simp [zmax,isCut]
  rw [←same] at fit
  have s:(m-1:Nat)≤v.span:=length
  have wider:DiskCovering.Geometry.Basic.SignedAngle.value (D.center (O D i)) (D.center (O D (path D i m)))≤a+b+v.span*0.44:=by
    have h:((m-1:Nat):ℝ)≤(v.span:ℝ):=by exact_mod_cast s
    change DiskCovering.Geometry.Basic.SignedAngle.value (D.center (O D i)) (D.center (O D (path D i m)))≤a+b+((m-1:Nat):ℝ)*0.44 at bound
    linarith only [h,bound]
  dsimp only
  rw [wedge]
  apply oriented v back ok slope fit fa fb wider dist (by simpa only [max,Rat.cast_ofNat] using sq)
  intro j val
  let p:=Unmarked.Model.ZeroCutPolar.plane j
  have data:Unmarked.Model.ZeroCutPolar.Plane.valid p:=⟨val.1,val.2.1,val.2.2 isCut⟩
  simpa only [DiskCovering.N30.Lower.B17.Ears.Caps.EarCapTariff.offset,DiskCovering.N30.Lower.B17.Ears.Caps.EarCapTariff.coefficient,isCut,ite_true,Rat.cast_mul,Rat.cast_ofNat] using planes p data

/-- The opposite triangle and its actual owner-to-owner segment pay one shared
affine tangent. This works for both the ordinary SOO and the true cut SOO. -/
theorem originalEdge (v:Rate) (back cut:Bool) (kind:v.triple=false) (steps:v.span=cut.toNat)
    (slope:0≤v.turn) (ok:check v 47 (region v)=true)
    (i j:Fin D.B) (f:D.Face) (ne:O D i≠O D j) (ai:O D i∈f.val) (aj:O D j∈f.val)
    (a b d:ℝ) (E:Edge cut d a b (B18.K9.Shell.Ears.NinePath.Retained.wedge D i j) (square D i j)
      (outerRadius D i) (outerRadius D j)):
    area f upperRadius+(v.turn:ℝ)*d-B18.K9.Shell.Ears.NinePath.Retained.wedge D i j+
      (atStart v back:ℝ)*radial (outerRadius D i)+(atEnd v back:ℝ)*radial (outerRadius D j)≤(v.ceiling:ℝ):=by
  obtain ⟨A,B,fa,fb,feet⟩:=E.footprint
  obtain ⟨S,sx,sy,rod,dist⟩:=E.located
  let z:=sqDist (D.center (O D i)) (D.center (O D j))/upperRadius^2
  have posU:0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have size:S.rod^2=z:=by
    change S.rod^2=4*((length (vsub (D.center (O D j)) (D.center (O D i)))/upperRadius)^2/4) at rod
    rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ)≠0),div_pow,length_sq] at rod
    change S.rod^2=sqDist (D.center (O D j)) (D.center (O D i))/upperRadius^2 at rod
    rw [sqDist_swap] at rod
    exact rod
  have broad:d≤0.5654:=by
    cases cut
    · have h:=E.short; simp_all; linarith
    · have h:=E.short; simp_all
  have fit:B18.Ears.B18Actual.TwoEars.Fan.Double.Fits (region v) (outerRadius D i) (outerRadius D j) d:=by
    simpa only [region,kind,Bool.false_eq_true,ite_false,B18.Ears.B18Actual.TwoEars.Fan.Double.Fits,Rat.cast_sub,Rat.cast_zero,
      Rat.cast_ofScientific,Rat.cast_one] using And.intro E.xrange (And.intro E.yrange (And.intro S.tx.le broad))
  have limit:z≤(zmax v:ℝ):=by
    have h:=pow_le_pow_left₀ S.rod_pos.le S.rod_hi 2
    rw [size] at h
    simpa only [zmax,kind,Bool.false_eq_true,ite_false,Rat.cast_ofNat] using (show z≤4 by linarith only [h])
  have foot:d≤A+B+v.span*0.44:=by cases cut <;> simpa [steps] using feet
  have measured:=S.measured
  rw [sx,sy] at measured
  have D0:=dist
  rw [size] at D0
  have bound (n:Nat) (good:valid v (Unmarked.Model.ZeroCutPolar.plane n)):
      area f upperRadius≤(DiskCovering.N30.Lower.B17.Ears.Caps.EarCapTariff.offset v (Unmarked.Model.ZeroCutPolar.plane n):ℝ)+(DiskCovering.N30.Lower.B17.Ears.Caps.EarCapTariff.coefficient v (Unmarked.Model.ZeroCutPolar.plane n):ℝ)*z:=by
    let p:=Unmarked.Model.ZeroCutPolar.plane n
    have hp:0<p.h:=good.1
    have vp:0<p.v:=good.2.1
    have hm:=Unmarked.Model.ZeroCutSupport.face D f ne ai aj (s:=2*p.h) (u:=p.h/p.v) (by positivity) (div_pos hp vp)
    have C0:0<(Unmarked.Model.ZeroCutSupport.C p.h p.v:ℝ):=by apply Rat.cast_pos.mpr;unfold Unmarked.Model.ZeroCutSupport.C;positivity
    have c:Classification.BoundaryFacePrices.intercept (2*p.h) (p.h/p.v)=Unmarked.Model.ZeroCutSupport.C p.h p.v:=by unfold Classification.BoundaryFacePrices.intercept Unmarked.Model.ZeroCutSupport.C;ring
    have t:Classification.BoundaryFacePrices.coefficient (2*p.h) (p.h/p.v)= -p.t/4:=by
      unfold Classification.BoundaryFacePrices.coefficient Unmarked.Model.ZeroCutPolar.Plane.t Unmarked.Model.ZeroCutSupport.T
      field_simp [hp.ne',vp.ne'];ring
    rw [c,t,←Unmarked.ZeroCutPhysical.radius_area D f] at hm
    have bigger:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ D.radius_nonneg (D.rho_lt.trans radius_lt_upperRadius).le 2) C0.le
    simp only [DiskCovering.N30.Lower.B17.Ears.Caps.EarCapTariff.offset,DiskCovering.N30.Lower.B17.Ears.Caps.EarCapTariff.coefficient,kind,Bool.false_eq_true,ite_false]
    change area f upperRadius≤(Unmarked.Model.ZeroCutSupport.C p.h p.v:ℝ)+(-p.t/4:ℚ)*z
    dsimp only [z]
    rw [neg_div] at hm
    field_simp [posU.ne']
    nlinarith only [bigger,hm]
  have paid:=oriented v back ok slope fit fa fb foot D0 limit bound
  linarith only [paid,measured]

end
end DiskCovering.N30.Lower.B17.Ears.Caps.EarCapGeometry

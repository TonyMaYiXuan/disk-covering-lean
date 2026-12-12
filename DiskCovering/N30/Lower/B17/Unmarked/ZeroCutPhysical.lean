module

public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutPolar
public import DiskCovering.N30.Lower.B17.Mothers.DoubleEarPrice

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroCutPhysical
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length length_nonneg length_sq length_vsub_triangle sqDist_eq sqNorm vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.N30.Lower.Classification Classification.ThreeEdge Classification.ShortCaps Classification.ShortSeparator
open DiskCovering.Geometry.UnitDiskVoronoi B16.StarFaceGeometry Classification.B17Profile.Switch.SeventeenProfile
open B18.TwoEars.Fan Model.ZeroCutPolar Classification.B17Profile.Outer.SeventeenProfile
open B18.Ears.B18Actual.TwoEars.Fan
open scoped Classical
noncomputable section

variable {n : ℕ} (D : RadialStrictVoronoiCover n Root.radius)
theorem region (i : Fin D.B) : (q:ℝ)-1≤Mothers.DoubleEarPrice.radius D i ∧ Mothers.DoubleEarPrice.radius D i≤(q:ℝ):=by
  have h:=B18.Ears.B18Actual.TwoEars.Fan.Double.region D (D.rho_lt.trans radius_lt_upperRadius) i
  change (q:ℝ)-1≤length (D.center (O D i))/upperRadius ∧ length (D.center (O D i))/upperRadius≤(q:ℝ) at h
  have eq : Mothers.DoubleEarPrice.radius D i=length (D.center (O D i))/upperRadius:=by
    rw [Mothers.DoubleEarPrice.radius,show (q:ℝ)=1/upperRadius by norm_num [q,upperRadius,upperRadiusQ]];ring
  simpa only [eq] using h

theorem radius_area (f : D.Face) : upperRadius^2*area f upperRadius=D.rho^2*area f D.rho:=by
  have h:=Classification.OwnerAreaBudget.positive_radius D
  have u:0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  unfold area
  field_simp [u.ne',h.ne']

theorem originalGeometry (i : Fin D.B) (m : ℕ) (lo : 1≤m) (hi : m≤8) (W : Chain D i (path D i m))
    (f g j : D.Face) (aF : O D i∈f.val) (pF : W.p∈f.val) (pG : W.p∈g.val)
    (sG : W.s∈g.val) (sJ : W.s∈j.val) (bJ : O D (path D i m)∈j.val) :
    let v:=path D i m
    let a:=D.center (O D i);let b:=D.center (O D v)
    let d:=DiskCovering.Geometry.Basic.SignedAngle.value a b;let z:=sqDist a b/upperRadius^2
    let x:=Mothers.DoubleEarPrice.radius D i;let y:=Mothers.DoubleEarPrice.radius D v
    let K:=|cutArea a (D.center W.p) (D.center W.s) b|/upperRadius^2+
      (area f upperRadius+area g upperRadius+area j upperRadius)
    B18.Ears.B18Actual.TwoEars.Fan.Double.Fits Model.ZeroCutPolar.region x y d ∧ z=(x-y)^2+4*x*y*Real.sin (d/2)^2 ∧ z≤36 ∧
      (∀p:Plane,p.valid → K≤3*(Model.ZeroCutSupport.C p.h p.v:ℝ)+(p.slope:ℝ)*z) ∧
      cross a b/(2*upperRadius^2)=x*y*Real.sin d/2:=by
  let v:=path D i m;let a:=D.center (O D i);let b:=D.center (O D v)
  let d:=DiskCovering.Geometry.Basic.SignedAngle.value a b;let z:=sqDist a b/upperRadius^2
  let x:=Mothers.DoubleEarPrice.radius D i;let y:=Mothers.DoubleEarPrice.radius D v
  let K:=|cutArea a (D.center W.p) (D.center W.s) b|/upperRadius^2+
      (area f upperRadius+area g upperRadius+area j upperRadius)
  have up:0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have d0:0≤d:=(Classification.ThreeEdge.footprint D W hU ⟨lo,by omega⟩).1
  have d1:d≤2:=(le_abs_self d).trans (Classification.ThreeEdge.endpoint_angle D W hU).le
  have fit:B18.Ears.B18Actual.TwoEars.Fan.Double.Fits Model.ZeroCutPolar.region x y d:=by
    simpa only [Model.ZeroCutPolar.region,B18.Ears.B18Actual.TwoEars.Fan.Double.Fits,Rat.cast_sub,Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat] using
      And.intro (region D i) (And.intro (region D v) (And.intro d0 d1))
  have iq : (q:ℝ)=1/upperRadius:=by norm_num [q,upperRadius,upperRadiusQ]
  have cos : Real.cos d=1-2*Real.sin (d/2)^2:=by
    have e:=Real.cos_two_mul (d/2)
    rw [show 2*(d/2)=d by ring] at e
    linarith only [e,Real.sin_sq_add_cos_sq (d/2)]
  have distance : z=(x-y)^2+4*x*y*Real.sin (d/2)^2:=by
    dsimp only [z,x,y,Mothers.DoubleEarPrice.radius]
    change sqDist a b/upperRadius^2=(((q:ℝ)*length a)-((q:ℝ)*length b))^2+_
    rw [sqDist_eq,←length_sq,←length_sq,DiskCovering.Geometry.Basic.SignedAngle.gram_value,show DiskCovering.Geometry.Basic.SignedAngle.value a b=d from rfl,cos,iq]
    field_simp [up.ne'];ring
  have rods {c e : Fin D.m} (h : VoronoiAdjacent D.center c e) : length (vsub (D.center c) (D.center e))≤2*D.rho:=by
    obtain ⟨_,w,l,r⟩:=h
    exact Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg
      (cell_distance_le D.covering l) (cell_distance_le D.covering r)
  have net:length (vsub a b)≤6*upperRadius:=by
    have first:=length_vsub_triangle a (D.center W.p) b
    have last:=length_vsub_triangle (D.center W.p) (D.center W.s) b
    linarith only [first,last,rods W.left,rods W.middle,rods W.right,hU]
  have limit:z≤36:=by
    have sq:=pow_le_pow_left₀ (length_nonneg _) net 2
    change sqDist a b/upperRadius^2≤36
    apply (div_le_iff₀ (sq_pos_of_pos up)).mpr
    rw [length_sq] at sq
    have e:sqNorm (vsub a b)=sqDist a b:=rfl
    rw [e] at sq
    nlinarith only [sq]
  have Tlines (p : Plane) (pass : p.valid) : K≤3*(Model.ZeroCutSupport.C p.h p.v:ℝ)+(p.slope:ℝ)*z:=by
    obtain ⟨ph,pv,pt,room⟩:=pass
    have h0:=Model.ZeroCutSupport.chain_three D W.left.1 W.middle.1 W.right.1 f g j aF pF pG sG sJ bJ ph pv pt room
    have hT:((Model.ZeroCutSupport.T p.h p.v:ℚ):ℝ)=(p.t:ℝ):=rfl
    rw [hT] at h0
    have h:|cutArea a (D.center W.p) (D.center W.s) b|+D.rho^2*(area f D.rho+area g D.rho+area j D.rho)≤
        3*(Model.ZeroCutSupport.C p.h p.v:ℝ)*D.rho^2-B18.Caps.Quad.B18Actual.QuadSquare.chordPrice (1/(p.t:ℝ))*sqDist a b:=h0
    have slope : (p.slope:ℝ)= -B18.Caps.Quad.B18Actual.QuadSquare.chordPrice (1/(p.t:ℝ)):=by
      have t:(0:ℝ)<(p.t:ℝ):=Rat.cast_pos.mpr pt
      have gt:(1:ℝ)<3*(p.t:ℝ)^2:=by exact_mod_cast room
      dsimp only [Model.ZeroCutPolar.Plane.slope,B18.Caps.Quad.B18Actual.QuadSquare.chordPrice]
      push_cast
      field_simp [t.ne',show (3*(p.t:ℝ)^2-1)≠0 by linarith only [gt],
        show (3:ℝ)-(1/(p.t:ℝ))^2≠0 by
          apply ne_of_gt
          rw [sub_pos,div_pow,one_pow,div_lt_iff₀ (sq_pos_of_pos t)];exact gt]
    have C0:0<(Model.ZeroCutSupport.C p.h p.v:ℝ):=by apply Rat.cast_pos.mpr;unfold Model.ZeroCutSupport.C;positivity
    have max:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ D.radius_nonneg hU.le 2) (show 0≤3*(Model.ZeroCutSupport.C p.h p.v:ℝ) by positivity)
    have f0:=radius_area D f;have g0:=radius_area D g;have j0:=radius_area D j
    dsimp only [K,z];rw [slope]
    field_simp [up.ne']
    nlinarith only [h,max,f0,g0,j0]
  have rwedge : cross a b/(2*upperRadius^2)=x*y*Real.sin d/2:=by
    rw [DiskCovering.Geometry.Basic.SignedAngle.cross_value]
    dsimp only [x,y,Mothers.DoubleEarPrice.radius]
    rw [iq]
    change _=1/upperRadius*length a*(1/upperRadius*length b)*Real.sin d/2
    field_simp [up.ne'];ring
  exact ⟨fit,distance,limit,Tlines,rwedge⟩

theorem three (i : Fin D.B) (m : ℕ) (lo : 1≤m) (hi : m≤8) (W : Chain D i (path D i m))
    (f g j : D.Face) (aF : O D i∈f.val) (pF : W.p∈f.val) (pG : W.p∈g.val)
    (sG : W.s∈g.val) (sJ : W.s∈j.val) (bJ : O D (path D i m)∈j.val) :
    let a:=D.center (O D i)
    let b:=D.center (O D (path D i m))
    |cutArea a (D.center W.p) (D.center W.s) b|/upperRadius^2+
      (area f upperRadius+area g upperRadius+area j upperRadius)+19.99*DiskCovering.Geometry.Basic.SignedAngle.value a b-
      cross a b/(2*upperRadius^2)+Model.ZeroCutOwners.credit ((Mothers.DoubleEarPrice.radius D i)^2)+
      Model.ZeroCutOwners.credit ((Mothers.DoubleEarPrice.radius D (path D i m))^2)≤37.8754:=by
  let v:=path D i m;let a:=D.center (O D i);let b:=D.center (O D v)
  let d:=DiskCovering.Geometry.Basic.SignedAngle.value a b;let z:=sqDist a b/upperRadius^2
  let x:=Mothers.DoubleEarPrice.radius D i;let y:=Mothers.DoubleEarPrice.radius D v
  let K:=|cutArea a (D.center W.p) (D.center W.s) b|/upperRadius^2+
      (area f upperRadius+area g upperRadius+area j upperRadius)
  obtain ⟨fit,distance,limit,Tlines,rwedge⟩:=originalGeometry D i m lo hi W f g j aF pF pG sG sJ bJ
  change K+19.99*d-cross a b/(2*upperRadius^2)+Model.ZeroCutOwners.credit (x^2)+Model.ZeroCutOwners.credit (y^2)≤_
  rw [rwedge]
  exact bound fit distance limit Tlines

end
end DiskCovering.N30.Lower.B17.Unmarked.ZeroCutPhysical

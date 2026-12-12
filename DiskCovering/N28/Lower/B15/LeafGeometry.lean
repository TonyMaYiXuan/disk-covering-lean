module

public import DiskCovering.N28.Lower.B15.LeafPrice

@[expose] public section

namespace DiskCovering.N28.Lower.B15.LeafGeometry
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross dot length length_nonneg length_sq sqDist_eq sqNorm sqNorm_nonneg vsmul vsub)
open Geometry.Radial (sqDist_swap)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax DiskCovering.N28.Lower.B15.CapContour DiskCovering.N28.Lower.B15.CapSeparation DiskCovering.N28.Lower.B15.CapFaces Geometry.FiniteComplex.FiniteBoundaryIntegral
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Wheel.PolarChordDistance
open scoped Classical BigOperators
noncomputable section

private theorem determinant (p q : Point) : cross p q≤length p*length q := by
  have gram : (cross p q)^2+(dot p q)^2=sqNorm p*sqNorm q := by unfold cross dot sqNorm; ring
  apply le_of_sq_le_sq _ (mul_nonneg (length_nonneg _) (length_nonneg _))
  rw [mul_pow,length_sq,length_sq]; linarith only [gram,sq_nonneg (dot p q)]

/-- The two parts of the same original cap use the identical end chord.
The perpendicular displacement of the inner corner is bounded by the two
actual rods leading to the endpoints. -/
private theorem pieces (a b c p : Point) (hb : length b≤(DiskCovering.N28.Lower.B15.LeafPrice.R:ℝ))
    (left : sqDist a p≤4) (right : sqDist p c≤4) :
    let z := sqDist a c/4
    (cross a b+cross b c+cross c p+cross p a)/2 ≤
      (DiskCovering.N28.Lower.B15.LeafPrice.R:ℝ)*Real.sqrt z+Real.sqrt (z*(4-z))-cross a c/2 := by
  let z := sqDist a c/4
  let e := vsub c a
  let h : Point := (p.1-(a.1+c.1)/2,p.2-(a.2+c.2)/2)
  have zs : 0≤z := div_nonneg (by unfold sqDist; positivity) (by norm_num)
  have ez : sqNorm e=4*z := by dsimp [e,z,sqNorm,sqDist,vsub]; ring
  have hl : sqNorm h+z=(sqDist a p+sqDist p c)/2 := by dsimp [h,z,sqNorm,sqDist]; ring
  have z4 : z≤4 := by linarith only [hl,sqNorm_nonneg h,left,right]
  have le : length e=2*Real.sqrt z := by
    apply (sq_eq_sq₀ (length_nonneg e) (by positivity)).mp
    rw [length_sq,ez,mul_pow,Real.sq_sqrt zs]; ring
  have outer := (determinant b e).trans (mul_le_mul_of_nonneg_right hb (length_nonneg e))
  rw [le] at outer
  have inner := determinant e h
  have hs : sqNorm h≤4-z := by linarith only [left,right,hl]
  have s : (Real.sqrt z*length h)^2≤z*(4-z) := by
    rw [mul_pow,Real.sq_sqrt zs,length_sq]; exact mul_le_mul_of_nonneg_left hs zs
  have sqrt : Real.sqrt z*length h≤Real.sqrt (z*(4-z)) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    simpa only [Real.sq_sqrt (mul_nonneg zs (sub_nonneg.mpr z4))] using s
  rw [le] at inner
  have id : cross a b+cross b c+cross c p+cross p a=cross b e+cross e h-cross a c := by
    dsimp only [e,h,vsub,cross]; ring
  change _≤(DiskCovering.N28.Lower.B15.LeafPrice.R:ℝ)*Real.sqrt z+Real.sqrt (z*(4-z))-cross a c/2
  rw [id]
  linarith only [outer,inner,sqrt]

variable {d : Fin 28→Point} {C : BoundaryCycle d} {h15 : C.count=15}
private theorem radius_bound (hn : NormalizedCover d upperRadius) (j : Fin 28) :
    length (point (d j))≤(DiskCovering.N28.Lower.B15.LeafPrice.R:ℝ) := by
  have hu : 0<upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have bound := hn.radial_wall j
  have w : (length (d j))≤(DiskCovering.N28.Lower.B15.LeafPrice.R:ℝ)*upperRadius := by
    apply le_of_sq_le_sq _ (by dsimp [DiskCovering.N28.Lower.B15.LeafPrice.R]; positivity)
    rw [length_sq]
    have cut : 1-upperRadius^2≤((DiskCovering.N28.Lower.B15.LeafPrice.R:ℝ)*upperRadius)^2 := by norm_num [upperRadius,upperRadiusQ,DiskCovering.N28.Lower.B15.LeafPrice.R]
    linarith only [bound,cut]
  change length (vsmul upperRadius⁻¹ (d j))≤_
  rw [Geometry.Basic.OrthogonalPhase.scale_length (inv_pos.mpr hu).le]
  simpa only [←div_eq_inv_mul] using (div_le_iff₀ hu).mpr w

theorem chart (hn : NormalizedCover d upperRadius) (a : Fin 15) (p : Point)
    (left : sqDist (pa h15 a 0) p≤4) (right : sqDist p (pa h15 a 2)≤4) :
    (cross (pa h15 a 0) (pa h15 a 1)+cross (pa h15 a 1) (pa h15 a 2)+
      cross (pa h15 a 2) p+cross p (pa h15 a 0))/2<357/100 := by
  let e := (DiskCovering.N28.Lower.B15.FanRuns.shift h15 a).map
  let u := pa h15 a
  let x := Minimality.ThreeFan.R (C:=C) (e 0)
  let y := Minimality.ThreeFan.R (C:=C) (e 2)
  let b (j : Fin 15) := Minimality.ThreeFan.beta (C:=C) (e j)
  let t (j : Fin 15) := delta C (e j)
  let g := t 0+t 1
  let z := sqDist (u 0) (u 2)/4
  have step (j : Fin 15) : t j≤b j+b (j+1) := by simpa only [t,b,e,next_shift] using Minimality.ThreeChain.turn_le hn (e j)
  have s0 := step 0
  have s1 := step 1
  change t 0 ≤ b 0+b 1 at s0
  change t 1 ≤ b 1+b 2 at s1
  have beta (j : Fin 15) : 0≤b j ∧ b j≤911/4000 ∧
      (DiskCovering.N28.Lower.B15.LeafPrice.M:ℝ)+151/20*(b j)^2≤Minimality.ThreeFan.R (C:=C) (e j) := Minimality.ThreeFan.from_owner hn _
  have gg : 0≤g := by
    have pos (j) : 0≤t j := mul_nonneg (by positivity) (Classification.OwnerPositive.turn_pos C hn
      (by norm_num [upperRadius,upperRadiusQ]) (e j)).le
    exact add_nonneg (pos _) (pos _)
  have gmax : g≤(DiskCovering.N28.Lower.B15.LeafPrice.cap:ℝ) := by
    dsimp only [g]; norm_num [DiskCovering.N28.Lower.B15.LeafPrice.cap]
    linarith only [s0,s1,(beta 0).2.1,(beta 1).2.1,(beta 2).2.1]
  have movement : 151/20*(max 0 (g-(DiskCovering.N28.Lower.B15.LeafPrice.cap:ℝ)/2))^2≤2*(x+y-2*(DiskCovering.N28.Lower.B15.LeafPrice.M:ℝ)) := by
    have B : max 0 (g-(DiskCovering.N28.Lower.B15.LeafPrice.cap:ℝ)/2)≤b 0+b 2 := by
      apply max_le (add_nonneg (beta _).1 (beta _).1)
      dsimp only [g]; norm_num [DiskCovering.N28.Lower.B15.LeafPrice.cap]
      linarith only [s0,s1,(beta 1).2.1]
    have bb := pow_le_pow_left₀ (le_max_left ..) B 2
    have rx := (beta 0).2.2
    have ry := (beta 2).2.2
    change (DiskCovering.N28.Lower.B15.LeafPrice.M:ℝ)+151/20*(b 0)^2≤x at rx
    change (DiskCovering.N28.Lower.B15.LeafPrice.M:ℝ)+151/20*(b 2)^2≤y at ry
    nlinarith only [bb,rx,ry,sq_nonneg (b 0-b 2)]
  obtain ⟨ph,rad,rr,lb,pts⟩ := phase_data (h15:=h15) hn a
  have base : u 0=polarPoint x ph := by
    have v := pts 0
    rw [show DiskCovering.N28.Lower.B15.CapContour.anglePrefix h15 a (0 : Fin 15).val = 0 by simp [DiskCovering.N28.Lower.B15.CapContour.anglePrefix, Minimality.OwnerChords15.pref], add_zero, rr] at v
    exact v
  have pre : DiskCovering.N28.Lower.B15.CapContour.anglePrefix (C:=C) (h15:=h15) a 2=g := by
    let t' := fun j : Fin 15 => delta C (e j)
    change Minimality.OwnerChords15.pref t' (1+1)=t' 0+t' 1
    rw [show Minimality.OwnerChords15.pref t' (1+1)=Minimality.OwnerChords15.pref t' 1+t' 1 from Minimality.OwnerChords15.step t' 1]
    rw [show Minimality.OwnerChords15.pref t' 1=Minimality.OwnerChords15.pref t' 0+t' 0 from Minimality.OwnerChords15.step t' 0]
    simp [Minimality.OwnerChords15.pref]
  have tip : u 2=polarPoint y (ph+g) := by
    have ht := pts 2
    change pa h15 a 2=polarPoint (rad 2) (ph+DiskCovering.N28.Lower.B15.CapContour.anglePrefix (C:=C) (h15:=h15) a 2) at ht
    rw [pre,rr] at ht
    exact ht
  have crossEq : cross (u 0) (u 2)=x*y*Real.sin g := by rw [base,tip,Geometry.FiniteComplex.FiniteSectorPacking.cross_polar,add_sub_cancel_left]
  have span : z=(x-y)^2/4+x*y*Real.sin (g/2)^2 := by
    dsimp only [z]; rw [base,tip,sqDist_eq,sqNorm_polarPoint,sqNorm_polarPoint,dot_polarPoint,add_sub_cancel_left]
    have c := Real.cos_two_mul (g/2)
    rw [show 2*(g/2)=g by ring] at c
    rw [show Real.cos g=1-2*Real.sin (g/2)^2 by nlinarith only [c,Real.sin_sq_add_cos_sq (g/2)]]
    ring
  have lens (j : Fin 15) : length (u j)=Minimality.ThreeFan.R (C:=C) (e j) :=
    Geometry.Basic.OrthogonalPhase.scale_length (by norm_num [upperRadius,upperRadiusQ]) _
  have minimum (j : Fin 15) : (DiskCovering.N28.Lower.B15.LeafPrice.M:ℝ)≤Minimality.ThreeFan.R (C:=C) (e j) := by
    have h := lb j
    rw [rr] at h
    change (DiskCovering.N28.Lower.B15.LeafPrice.M : ℝ) ≤ upperRadius⁻¹ * length (d (ow h15 a j))
    norm_num [DiskCovering.N28.Lower.B15.LeafPrice.M]
    exact h
  have maximum (j : Fin 15) : Minimality.ThreeFan.R (C:=C) (e j)≤(DiskCovering.N28.Lower.B15.LeafPrice.R:ℝ) := by
    rw [←lens j]
    exact radius_bound hn (ow h15 a j)
  have x0 : (DiskCovering.N28.Lower.B15.LeafPrice.M:ℝ)≤x := minimum 0
  have y0 : (DiskCovering.N28.Lower.B15.LeafPrice.M:ℝ)≤y := minimum 2
  have xR : x≤(DiskCovering.N28.Lower.B15.LeafPrice.R:ℝ) := maximum 0
  have yR : y≤(DiskCovering.N28.Lower.B15.LeafPrice.R:ℝ) := maximum 2
  have zz : 0≤z := div_nonneg (by unfold sqDist; positivity) (by norm_num)
  have z4 : z≤4 := by
    have bound := Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le (r:=2) (p:=u 0) (q:=u 2) (c:=p)
      (by norm_num; exact left) (by rw [sqDist_swap]; norm_num; exact right)
    dsimp only [z]; norm_num at bound; linarith only [bound]
  have paid : (DiskCovering.N28.Lower.B15.LeafPrice.R:ℝ)*Real.sqrt z + Real.sqrt (z*(4-z))-x*y*Real.sin g/2<357/100 := by
    rcases le_total x y with xy|yx
    · exact DiskCovering.N28.Lower.B15.LeafPrice.strict ⟨x,y,g,z,xy,x0,yR,gg,gmax,movement,span,zz,z4⟩
    · let D : DiskCovering.N28.Lower.B15.LeafPrice.Actual := ⟨y,x,g,z,yx,y0,xR,gg,gmax,by simpa only [add_comm y x] using movement,
          by rw [span]; ring,zz,z4⟩
      simpa only [D,mul_comm y x] using DiskCovering.N28.Lower.B15.LeafPrice.strict D
  have cut := pieces (u 0) (u 1) (u 2) p (radius_bound hn _) left right
  rw [crossEq] at cut
  exact cut.trans_lt paid

end
end DiskCovering.N28.Lower.B15.LeafGeometry

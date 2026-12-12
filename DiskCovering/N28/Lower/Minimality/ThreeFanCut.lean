module

public import DiskCovering.N28.Lower.Minimality.ThreeFanPrice
public import DiskCovering.N28.Lower.Minimality.FourFan16

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.ThreeFan
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross sqDist_eq)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.OwnerCycleRotation (shifted next_shift)
open DiskCovering.N28.Lower.Minimality.OwnerEdgeTax DiskCovering.N28.Lower.Minimality.TwoSideCapacity Classification.OwnerJensen
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation Geometry.Wheel.PolarChordDistance
open scoped BigOperators Classical
noncomputable section
variable {d : Fin 27 → Point} {C : BoundaryCycle d} {h16 : C.count=16}

def gap3 (h16 : C.count=16) (a : Fin 16) :=
  delta C (shifted h16 a 0)+delta C (shifted h16 a 1)+delta C (shifted h16 a 2)

theorem support (hn : NormalizedCover d upperRadius) (a : Fin 16) (y : Point)
    (hl : sqDist (pa h16 a 0) y≤4) (hr : sqDist (pa h16 a 3) y≤4) :
    (slope:ℝ)*gap3 h16 a-861/100≤cross (pa h16 a 0) (pa h16 a 3)/2+
      (b:ℝ)*sqDist (pa h16 a 0) (pa h16 a 3)-2/(u:ℝ)+(k:ℝ) := by
  let e := shifted h16 a
  let p := pa h16 a
  let x := gap3 h16 a
  have n0 : C.next (e 0)=e 1 := next_shift h16 a 0
  have n1 : C.next (e 1)=e 2 := next_shift h16 a 1
  have n2 : C.next (e 2)=e 3 := next_shift h16 a 2
  have proj := product (j:=e 0) hn
  dsimp only at proj
  rw [n0,n1,n2] at proj
  obtain ⟨t,r,lens,lo,P⟩ := phase_data (h16:=h16) hn a
  have base : p 0=polarPoint (r 0) t := by simpa [p,DiskCovering.N28.Lower.Minimality.TwoSideCapacity.anglePrefix] using P 0
  have pref : DiskCovering.N28.Lower.Minimality.TwoSideCapacity.anglePrefix (C:=C) (h16:=h16) a 3=x := by
    let q := fun j : Fin 16 => delta C (e j)
    have supp : (Finset.univ.filter (fun j : Fin 16 => j.val<3))=({0,1,2}:Finset (Fin 16)) := by decide
    change (∑ j,if j.val<3 then q j else 0)=q 0+q 1+q 2
    rw [←Finset.sum_filter,supp]
    simp [Finset.sum_insert,add_assoc]
  have target : p 3=polarPoint (r 3) (t+x) := by
    rw [←pref]
    exact P 3
  have hradius : (M:ℝ)^2+129/10*(max 0 (x-911/1000))^2≤r 0*r 3 := by
    rw [lens 0,lens 3]
    exact proj
  have positive (i : Fin 16) : 0≤delta C (e i) := mul_nonneg (by positivity)
    (Classification.OwnerPositive.turn_pos C hn (by norm_num [upperRadius,upperRadiusQ]) _).le
  have x0 : 0≤x := add_nonneg (add_nonneg (positive 0) (positive 1)) (positive 2)
  have far : x≤2*Real.pi-5/4 := by
    change delta C (e 0)+delta C (e 1)+delta C (e 2)≤_
    linarith only [increment_upper hn (e 0),increment_upper hn (e 1),increment_upper hn (e 2),Real.pi_gt_three]
  have d0 : sqDist (p 0) (p 3)≤4*(2:ℝ)^2 := Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le (r:=2) (c:=y)
    (by simpa only [show (2:ℝ)^2=4 by norm_num] using hl) (by simpa only [show (2:ℝ)^2=4 by norm_num] using hr)
  have x1 : x≤5/4 := by
    by_contra! high
    have H := sqDist_gt_of_radial_sum base target (eta:=x) (congrArg Real.cos (by ring)) (r:=2) (by norm_num)
      (H:=343/100) (by norm_num) (by linarith only [lo 0,lo 3]) (angleMin:=5/4) (by norm_num)
      (by linarith [Real.pi_gt_three]) ⟨high.le,far⟩ (by
        have hh := Real.sin_ge_sub_cube (show (0:ℝ)≤5/8 by norm_num)
        norm_num at hh ⊢; linarith only [hh])
    exact (not_lt_of_ge d0) H
  have area : cross (p 0) (p 3)=r 0*r 3*Real.sin x := by
    rw [base,target,Geometry.FiniteComplex.FiniteSectorPacking.cross_polar,add_sub_cancel_left]
  have chord : sqDist (p 0) (p 3)=(r 0-r 3)^2+4*r 0*r 3*Real.sin (x/2)^2 := by
    rw [base,target,sqDist_eq,sqNorm_polarPoint,sqNorm_polarPoint,dot_polarPoint,add_sub_cancel_left]
    have circle := Real.cos_two_mul (x/2)
    rw [show 2*(x/2)=x by ring] at circle
    rw [show Real.cos x=1-2*Real.sin (x/2)^2 by nlinarith only [circle,Real.sin_sq_add_cos_sq (x/2)]]
    ring
  change (slope:ℝ)*x-861/100≤cross (p 0) (p 3)/2+(b:ℝ)*sqDist (p 0) (p 3)-2/(u:ℝ)+(k:ℝ)
  rw [area,chord]
  have H := price x0 x1 hradius
  have b0 : (0:ℝ)≤(b:ℝ) := by norm_num [b,u]
  nlinarith only [H,mul_nonneg b0 (sq_nonneg (r 0-r 3))]

structure Cap (h16 : C.count=16) (a : Fin 16) where
  site : Fin 27
  inner : site∉unitBoundaryCells d
  face : Fin 3 → VoronoiFace d
  corner (j : Fin 3) : Corner (face j) (owner h16 a (Fin.ofNat 16 j.val))
    (owner h16 a (Fin.ofNat 16 (j.val+1))) site
  left : VoronoiFace d
  right : VoronoiFace d
  lsite : site∈left.val
  rsite : site∈right.val
  lend : owner h16 a 0∈left.val
  rend : owner h16 a 3∈right.val

def loss (f : VoronoiFace d) := A-value f
def payment (flip : Bool) (f g : VoronoiFace d) := if flip then loss f/2+loss g else loss f+loss g/2

/-- The physical three-face patch pays from its two actual lateral SSO
faces. The shared side can be given half weight in either orientation. -/
theorem Cap.priced {a : Fin 16} (V : Cap h16 a) (hn : NormalizedCover d upperRadius) (flip : Bool) :
    (slope:ℝ)*gap3 h16 a-861/100 ≤
      (∑ j : Fin 3, (ownerCost C (shifted h16 a (Fin.ofNat 16 j.val))-value (V.face j)))+
      payment flip V.left V.right := by
  let p := pa h16 a
  let y := point (d V.site)
  have hl := scaled_side hn V.lend V.lsite
  have hr := scaled_side hn V.rend V.rsite
  have hlp := cut_sides hn V.lend V.lsite (fun he => V.inner (he ▸ C.owner_boundary (shifted h16 a 0)))
  have hrp := cut_sides hn V.rend V.rsite (fun he => V.inner (he ▸ C.owner_boundary (shifted h16 a 3)))
  have H := support hn a y hl hr
  have cut := cut_area (p 0) (p 3) y
  have q (j : Fin 3) : value (V.face j)=faceArea (p (Fin.ofNat 16 j.val)) (p (Fin.ofNat 16 (j.val+1))) y :=
    scaled_area (V.corner j)
  have sum : (∑ j : Fin 3, (ownerCost C (shifted h16 a (Fin.ofNat 16 j.val))-value (V.face j)))=
      cross (p 0) (p 3)/2-faceArea (p 0) (p 3) y := by
    rw [Fin.sum_univ_three]
    simp only [q,owner_cost]
    change cross (p 0) (p 1)/2-faceArea (p 0) (p 1) y+
      (cross (p 1) (p 2)/2-faceArea (p 1) (p 2) y)+
      (cross (p 2) (p 3)/2-faceArea (p 2) (p 3) y)=_
    dsimp only [cross,faceArea]; ring
  have sqrt3 : 17320508/10000000≤Real.sqrt 3 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [sum]
  change (slope:ℝ)*gap3 h16 a-861/100≤cross (p 0) (p 3)/2+
      (b:ℝ)*sqDist (p 0) (p 3)-2/(u:ℝ)+(k:ℝ) at H
  change value V.left+sqDist (p 0) y/(4*(u:ℝ))≤_ ∧ value V.left/2+sqDist (p 0) y/(4*(u:ℝ))≤_ at hlp
  change value V.right+sqDist (p 3) y/(4*(u:ℝ))≤_ ∧ value V.right/2+sqDist (p 3) y/(4*(u:ℝ))≤_ at hrp
  norm_num only [k,u,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat] at H cut hlp hrp
  cases flip <;> dsimp [payment,loss,A] <;> linarith only [H,cut,hlp.1,hlp.2,hrp.1,hrp.2,sqrt3]

end
end DiskCovering.N28.Lower.Minimality.ThreeFan

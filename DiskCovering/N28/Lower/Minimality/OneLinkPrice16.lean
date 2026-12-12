module

public import DiskCovering.N28.Lower.Minimality.ShallowFive16
meta import DiskCovering.N28.Lower.Minimality.ShallowFive16

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.FiveStar.Shallow16
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross sqNorm)
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation DiskCovering.N28.Lower.Minimality.TwoSideCapacity DiskCovering.N28.Lower.Minimality.OwnerEdgeTax OwnerEdgeTax.Scalar Classification.OwnerCycleRotation
open Classification.OwnerJensen (edgeTurn)
open scoped BigOperators Classical
noncomputable section
variable {d : Fin 27 → Point} {C : BoundaryCycle d}

def unused : Finset (Fin 16) := Finset.univ.filter (fun j => j≠0 ∧ j≠1 ∧ j≠15)
def μ : ℝ := 13517/100000
def κ : ℝ := 3441/10000
def fee : ℝ := 357086/1000000
def oneCap : ℝ := 2500888/1000000
def t : ℝ := 970365/100000

theorem one_side (hn : NormalizedCover d upperRadius) {f : VoronoiFace d} {a b : Fin 27} (he : (a,b)∈sides f) :
    value f+κ*sqDist (point (d a)) (point (d b))≤oneCap ∧
    value f+fee-μ*sqDist (point (d a)) (point (d b))≤A := by
  obtain ⟨x,y,hz,h4,hx,hy,eq⟩ := side_data hn he
  let z := sqDist (point (d a)) (point (d b))
  change x^2≤z at hx
  change y^2≤4*z-z^2 at hy
  have tx (v : ℝ) : 2*v*x≤z+v^2 := by nlinarith only [hx,sq_nonneg (x-v)]
  have ty (p v : ℝ) : 2*v*y≤(4-2*p)*z+p^2+v^2 := by nlinarith only [hy,sq_nonneg (y-v),sq_nonneg (z-p)]
  have sqrt3 : 17320508/10000000≤Real.sqrt 3 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  change value f+κ*z≤_ ∧ value f+fee-μ*z≤_
  change 0≤z at hz
  change z≤4 at h4
  rw [eq]
  dsimp only [κ,oneCap,fee,μ,A]
  constructor
  · linarith only [hz,h4,tx (1941164/1000000),ty (3768117/1000000) (934753/1000000)]
  · linarith only [hz,h4,sqrt3,tx (3/2),ty (9/4) (1984313/1000000)]

/-- Paired endpoint coefficients use the squared norms of the same original
owners as the real wedge and chord. The finite-difference test checks the
whole three-parameter switching chart. -/
theorem shared_edge (hn : NormalizedCover d upperRadius) (i : Fin C.count) (j : Fin 16) :
    t*delta C i ≤ (DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.sharedCap j:ℝ)+ownerCost C i-(DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.sharedPrice j:ℝ)*ownerZ C i+
      (DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.potential j:ℝ)*sqNorm (point (d (C.owner i)))-
      (DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.potential (j+1):ℝ)*sqNorm (point (d (C.owner (C.next i)))) := by
  obtain ⟨K⟩ := chart_of_owner C hn i
  let p := siteXY K.s K.u
  let v := siteXY K.s K.v
  have hp : 0<p.1 := by have := (site_window K.radius K.left).1; dsimp [p]; linarith
  have hv : 0<v.1 := by have := (site_window K.radius K.right).1; dsimp [v]; linarith
  have pos := mul_pos (show 0<2*Real.pi by positivity)
    (Classification.OwnerPositive.turn_pos C hn (by norm_num [upperRadius,upperRadiusQ]) i)
  have angle : delta C i=Real.arctan (v.2/v.1)-Real.arctan (p.2/p.1) :=
    K.turn.symm.trans (Geometry.Basic.SignedAngle.value_eq_axisPhase_sub hp hv)
  have remainder : Monotone (fun x : ℝ => P x-Real.arctan x) := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun x => x^6/(1+x^2)) _ (fun x => by positivity)
    intro x
    convert (deriv_P x).sub (Real.hasDerivAt_arctan x) using 1
    field_simp [show 1+x^2 ≠ 0 by positivity]
    ring
  change 0<delta C i at pos
  have ordered : p.2/p.1≤v.2/v.1 := Real.arctan_strictMono.le_iff_le.mp (by linarith only [angle,pos])
  have xy := remainder ordered
  have h : 0<DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.shared realOps j K.s K.u K.v := DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.full_support (.inr j) K.radius K.left K.right K.order
  let normSq (u : ℝ) := (site realOps K.s u).x*(site realOps K.s u).x+
    (site realOps K.s u).y*(site realOps K.s u).y
  change 0 < pricedAt realOps (970365/100000) (DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.sharedCap j)
    (DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.sharedPrice j) K.s K.u K.v (site realOps K.s K.u) (site realOps K.s K.v)+
    (DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.potential j:ℝ)*normSq K.u-
    (DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.potential (j+1):ℝ)*normSq K.v at h
  rw [priced_value _ _ _ _ _ _ hp.ne' hv.ne'] at h
  have norm (u : ℝ) : normSq u=sqNorm (siteXY K.s u) := by simp [normSq,sqNorm,siteXY,pow_two]
  rw [norm,norm] at h
  change 0<(DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.sharedCap j:ℝ)+cross p v/2-((970365/100000:ℚ):ℝ)*(P (v.2/v.1)-P (p.2/p.1))-
    (DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.sharedPrice j:ℝ)*sqDist p v+(DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.potential j:ℝ)*sqNorm p-
    (DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.potential (j+1):ℝ)*sqNorm v at h
  change t*delta C i≤(DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.sharedCap j:ℝ)+cross (scaled upperRadius _) (scaled upperRadius _)/2-
    _*sqDist (scaled upperRadius _) (scaled upperRadius _)+_*sqNorm (scaled upperRadius _)-
    _*sqNorm (scaled upperRadius _)
  rw [←K.area,←K.chord,←K.leftNorm,←K.rightNorm,angle]
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at h
  dsimp only [t]
  linarith only [h,xy]

theorem one_link_price (hn : NormalizedCover d upperRadius) (h16 : C.count=16) (a : Fin 16) :
    27*A+4*oneCap < (∑ j,ownerCost C j)+13*fee-
      μ*(∑ j∈unused,ownerZ C (shifted h16 a j))-κ*ownerZ C (shifted h16 a 0) := by
  let e := shifted h16 a
  let z := fun j => ownerZ C (e j)
  let v := fun j : Fin 16 => (DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.potential j:ℝ)*sqNorm (point (d (C.owner (e j))))
  have row (j : Fin 16) : t*delta C (e j) ≤ (DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.sharedCap j:ℝ)+ownerCost C (e j)-
      (DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.sharedPrice j:ℝ)*z j+v j-v (j+1) := by
    simpa only [e,v,z,next_shift] using shared_edge hn (e j) j
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => row j)
  have turn : (∑ j,delta C j)=2*Real.pi := by
    simp only [delta,←Finset.mul_sum]
    have oneTurn : ∑ i, edgeTurn C i = 1 :=
      Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one C hn (by norm_num [upperRadius,upperRadiusQ])
    rw [oneTurn,mul_one]
  have cycle : (∑ j : Fin 16,v (j+1))=∑ j,v j := by
    simpa only [finRotate_apply] using Equiv.sum_comp (finRotate 16) v
  have coeff : (∑ j : Fin 16,(DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.sharedPrice j:ℝ)*z j)=κ*z 0+μ*∑ j∈unused,z j := by
    have hh (j : Fin 16) : (DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.sharedPrice j:ℝ)*z j=
        (if j=0 then κ*z 0 else 0)+(if j∈unused then μ*z j else 0) := by
      by_cases h0 : j=0
      · subst j
        norm_num [DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.sharedPrice,unused,κ]
      · by_cases skip : j=1 ∨ j=15
        · have h : j∉unused := by simp only [unused,Finset.mem_filter,Finset.mem_univ,true_and]; tauto
          simp [DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.sharedPrice,h0,skip,h]
        · have h : j∈unused := by simp only [unused,Finset.mem_filter,Finset.mem_univ,true_and]; tauto
          norm_num [DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.sharedPrice,h0,skip,h,μ]
    simp_rw [hh]
    rw [Finset.sum_add_distrib]
    have disc : (∑ j : Fin 16,if j∈unused then μ*z j else 0)=μ*∑ j∈unused,z j := by
      rw [←Finset.sum_filter]
      simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,←Finset.mul_sum]
    simp [disc]
  have scalarQ : (∑ j : Fin 16,DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.sharedCap j)=20533716/1000000 := by native_decide
  have scalar : (∑ j : Fin 16,(DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.sharedCap j:ℝ))=20533716/1000000 := by
    rw [←Rat.cast_sum,scalarQ]
    norm_num
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
    e.sum_comp,turn,cycle,coeff,scalar] at H
  have rt : Real.sqrt 3≤17320509/10000000 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  dsimp only [z,e,t] at H
  dsimp only [A,fee,oneCap]
  linarith only [H,rt,Real.pi_gt_d6]

end
end DiskCovering.N28.Lower.Minimality.FiveStar.Shallow16

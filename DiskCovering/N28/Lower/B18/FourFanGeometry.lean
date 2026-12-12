module

public import DiskCovering.N28.Lower.Classification.BoundaryRotation
public import DiskCovering.N28.Lower.B18.FourFanSupport
public import DiskCovering.N28.Lower.Classification.AnnularReading

@[expose] public section

namespace DiskCovering.N28.Lower.B18.FourFan
open DiskCovering.N28.Lower.Classification (boundary_next_eq_finRotate)
open Root (upperRadius upperRadiusQ)
open DiskCovering.N28.Lower.B18.FourFan.Grid Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Classification.OwnerJensen Energy.SupportCapacity.UnitCircleFootprint
open Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation Geometry.Radial.BoundaryCenterWinding Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28 → Point} {C : BoundaryCycle d}

def rotate (h : C.count=18) (a : Fin C.count) := (Classification.AnnularReading.around h a false).map
theorem rotate_zero (h : C.count=18) (a : Fin C.count) : rotate h a 0=a :=
  Classification.AnnularReading.around_zero h a false
theorem rotated_next (h : C.count=18) (a : Fin C.count) (i : Fin 18) : C.next (rotate h a i)=rotate h a (i+1) := by
  simpa only [rotate,(boundary_next_eq_finRotate C),finRotate_apply] using ((Classification.AnnularReading.around h a false).step i).symm

theorem cost_of_edge (hn : NormalizedCover d upperRadius) (a : Fin C.count) (F : VoronoiFace d)
    (edge : (C.owner a,C.owner (C.next a))∈sides F) (i j : Cell)
    (ri : (r i:ℝ)≤rad C a ∧ rad C a≤(R i:ℝ)) (rj : (r j:ℝ)≤rad C (C.next a) ∧ rad C (C.next a)≤(R j:ℝ))
    (h : delta C a≤(ang i:ℝ)+(ang j:ℝ)) :
    (bound i j:ℝ)≤ownerCost C a+A-value F-(P:ℝ)*delta C a := by
  let δ:=delta C a
  have dz : 0≤δ := mul_nonneg (by positivity) (Classification.OwnerPositive.turn_pos C hn (by norm_num [upperRadius,upperRadiusQ]) a).le
  obtain ⟨u,up,uq⟩:=polar_edge hn a
  obtain ⟨crossEq,sqEq⟩:=pair_polar up uq
  have ri0 : (0:ℝ)≤(r i:ℝ) := (by exact_mod_cast (radii_ok i).1.le)
  have rj0 : (0:ℝ)≤(r j:ℝ) := (by exact_mod_cast (radii_ok j).1.le)
  have mass:=mul_le_mul ri.1 rj.1 rj0 (ri0.trans ri.1)
  have high:=mul_le_mul ri.2 rj.2 (rj0.trans rj.1) ((ri0.trans ri.1).trans ri.2)
  obtain ⟨x,y,hz,_,hx,hy,hface⟩:=side_data hn edge
  refine ordinary i j dz h mass (by exact congrArg (·/2) crossEq) ?_
    (hface.le.trans (side_cap (index i j) hz hx hy))
  rw [sqEq]
  have a0 : ((R i:ℝ)-(r j:ℝ))≤(diff i j:ℝ) := by exact_mod_cast (le_max_left (R i-r j) (R j-r i))
  have b0 : ((R j:ℝ)-(r i:ℝ))≤(diff i j:ℝ) := by exact_mod_cast (le_max_right (R i-r j) (R j-r i))
  have abs : |rad C a-rad C (C.next a)|≤(diff i j:ℝ) := by
    exact abs_le.mpr ⟨by linarith only [ri.1,rj.2,b0],by linarith only [ri.2,rj.1,a0]⟩
  have gap:=pow_le_pow_left₀ (abs_nonneg _) abs 2
  rw [sq_abs] at gap
  have half : 0≤δ/2 := by linarith only [dz]
  have dh : δ/2≤Real.pi := by
    have hi : (ang i:ℝ)<1/4 := by
      simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
        (Rat.cast_lt (K := ℝ)).2 (radii_ok i).2.2.2.2
    have hj : (ang j:ℝ)<1/4 := by
      simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
        (Rat.cast_lt (K := ℝ)).2 (radii_ok j).2.2.2.2
    dsimp [δ]; linarith only [hi,hj,h,Real.pi_gt_three]
  have sh := pow_le_pow_left₀ (Real.sin_nonneg_of_mem_Icc ⟨half,dh⟩) (Real.sin_le half) 2
  have mult:=mul_le_mul high sh (sq_nonneg _) (mul_nonneg ((ri0.trans ri.1).trans ri.2) ((rj0.trans rj.1).trans rj.2))
  dsimp only [δ] at mult
  linarith only [gap,mult]

end
end DiskCovering.N28.Lower.B18.FourFan

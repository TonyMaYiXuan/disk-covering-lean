module

public import DiskCovering.N26.Lower.Residual.StarSources

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star
open DiskCovering.N26.Lower.Exact (workingUpper)
open Geometry.Basic (length length_nonneg length_sq sqNorm vsub)
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.N26.Lower.Residual.ShellTurns DiskCovering.N26.Lower.Classification DiskCovering.N26.Lower.Minimality Geometry.UnitDiskVoronoi Geometry.CentralPatch.CentralBarrier
open Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree Geometry.Basic.VectorAngle Geometry.Circle.HarmonicCircleMass DiskCovering.N26.Lower.Residual.Star.Envelope
open scoped Classical BigOperators
noncomputable section

variable {D : RadialStrictVoronoiCover 26 workingUpper} (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D))

def deepCost (z i : Fin D.m) : ℝ :=
  if i∈neighbors D.center z then capMass (b:ℝ) 1 (length (scaledSite D.center i))
    (length (vsub (scaledSite D.center i) (scaledSite D.center z))) (sqNorm (scaledSite D.center z))
  else 0

def testCost (i : Fin D.m) : ℝ := testAperture (testR:ℝ) (length (scaledSite D.center i))

def shellCharge (z : Fin D.m) (i : Fin C.cycle.length) : ℝ :=
  (pTest:ℝ)*testCost (D:=D) (C.cycle.vertex i)+(pStar:ℝ)*deepCost (D:=D) z (C.cycle.vertex i)

theorem site_sum {z : Fin D.m} (hz : deepSites D.center={z})
    (shell : Finset.univ.image C.cycle.vertex=shellSites D.center)
    (f : Fin D.m → ℝ) :
    (∑ j : Fin D.m,f j)=(∑ i : Fin D.B,f (D.boundary.owner i))+
      (∑ i : Fin C.cycle.length,f (C.cycle.vertex i))+f z := by
  have own : Finset.univ.image D.boundary.owner=unitBoundaryCells D.center := by
    ext j; simp only [Finset.mem_image,Finset.mem_univ,true_and,D.boundary.owner_range]
  have o := Finset.sum_sdiff (f:=f) (Finset.subset_univ (unitBoundaryCells D.center))
  have s := Finset.sum_sdiff (f:=f) (show shellSites D.center⊆interiorSites D.center from Finset.filter_subset _ _)
  change (∑ i∈deepSites D.center,f i)+(∑ i∈shellSites D.center,f i)=_ at s
  change (∑ i∈interiorSites D.center,f i)+(∑ i∈unitBoundaryCells D.center,f i)=_ at o
  rw [hz,←shell,Finset.sum_image C.cycle.vertex_injective.injOn,Finset.sum_singleton] at s
  rw [←own,Finset.sum_image D.boundary.owner_injective.injOn] at o
  linarith only [s,o]

theorem outer_apertures :
    Real.pi≤∑ i : Fin D.B,testAperture (Q:ℝ) (ownerRadius (D:=D) i) := by
  have H := owner_test_circle D le_rfl
  have own : Finset.univ.image D.boundary.owner=unitBoundaryCells D.center := by
    ext j; simp only [Finset.mem_image,Finset.mem_univ,true_and,D.boundary.owner_range]
  rw [←own,Finset.sum_image D.boundary.owner_injective.injOn] at H
  simpa only [Q,workingUpper,Rat.cast_div,Rat.cast_ofNat,ownerRadius,one_div,inv_div] using H

private theorem deep_apertures {z : Fin D.m} (hz : deepSites D.center={z})
    (near : neighbors D.center z ⊆ Finset.univ.image C.cycle.vertex) :
    Real.pi≤∑ i : Fin C.cycle.length,deepCost (D:=D) z (C.cycle.vertex i) := by
  have hzin : z∈deepSites D.center := by rw [hz]; simp
  have d := deep_radius D le_rfl hz
  have er : length (scaledSite D.center z)≤(E:ℝ) := d.trans (by norm_num [workingUpper,E])
  have sq : sqNorm (scaledSite D.center z)≤(E:ℝ)^2 := by
    rw [←length_sq]; nlinarith only [mul_self_le_mul_self (length_nonneg _) er]
  have bnd := neighbor_mass D le_rfl (mem_interiorSites.mp (Finset.mem_sdiff.mp hzin).1)
    (b:=(b:ℝ)) (u:=1) (h:=(E:ℝ)) (by norm_num) (by norm_num [E]) sq
    (by norm_num [densityMinimum,minimumPoint,E,b])
  let S := Finset.univ.image C.cycle.vertex
  have htrim : (∑ i∈S,deepCost (D:=D) z i)=∑ i∈neighbors D.center z,deepCost (D:=D) z i := by
    symm
    apply Finset.sum_subset near
    intro i _ out; simp [deepCost,out]
  rw [Finset.sum_image C.cycle.vertex_injective.injOn] at htrim
  rw [htrim]
  have equal : (∑ i∈neighbors D.center z,deepCost (D:=D) z i) =
      ∑ i∈neighbors D.center z,capMass (b:ℝ) 1 (length (scaledSite D.center i))
        (length (vsub (scaledSite D.center i) (scaledSite D.center z))) (sqNorm (scaledSite D.center z)) :=
    Finset.sum_congr rfl (fun i hi => ite_eq_left hi)
  rw [equal]
  exact bnd

theorem all_prices_lower {z : Fin D.m} (hz : deepSites D.center={z})
    (shell : Finset.univ.image C.cycle.vertex=shellSites D.center)
    (near : neighbors D.center z⊆Finset.univ.image C.cycle.vertex) :
    Real.pi*((pOuter:ℝ)+(pStar:ℝ)+(pTest:ℝ))≤
      (∑ i : Fin D.B,ownerCost (ownerRadius (D:=D) i))+(∑ i,shellCharge C z i) := by
  have outer := outer_apertures (D:=D)
  have de := deep_apertures C hz near
  have test := test_circle D le_rfl (R:=(testR:ℝ)) (by norm_num [testR])
    (by norm_num [testR,workingUpper])
  change Real.pi≤ ∑ j : Fin D.m,testCost (D:=D) j at test
  rw [site_sum C hz shell] at test
  have zr := deep_radius D le_rfl hz
  let x := length (scaledSite D.center z)
  have low : x≤(E:ℝ) := zr.trans (by norm_num [E,workingUpper])
  have z0 : testCost (D:=D) z=0 := by
    change testAperture (testR:ℝ) x=0
    unfold testAperture
    split_ifs with zero
    · rfl
    · apply Real.arccos_of_one_le
      have Rpos : (0:ℝ)<testR := by norm_num [testR]
      have pos : 0<x := lt_of_le_of_ne (length_nonneg _) (Ne.symm zero)
      apply (le_div_iff₀ (by positivity)).2
      norm_num [testR,E] at low ⊢
      nlinarith only [low,sq_nonneg x]
  rw [z0,add_zero] at test
  simp only [ownerCost,shellCharge,Finset.sum_add_distrib,←Finset.mul_sum]
  change Real.pi*((pOuter:ℝ)+(pStar:ℝ)+(pTest:ℝ))≤
    (pOuter:ℝ)*(∑ i : Fin D.B,testAperture (Q:ℝ) (ownerRadius (D:=D) i))+
    (pTest:ℝ)*(∑ i : Fin D.B,testCost (D:=D) (D.boundary.owner i))+
    ((pTest:ℝ)*(∑ i,testCost (D:=D) (C.cycle.vertex i))+(pStar:ℝ)*(∑ i,deepCost (D:=D) z (C.cycle.vertex i)))
  nlinarith only [mul_le_mul_of_nonneg_left outer (by norm_num [pOuter] : 0≤(pOuter:ℝ)),
    mul_le_mul_of_nonneg_left test (by norm_num [pTest] : 0≤(pTest:ℝ)),
    mul_le_mul_of_nonneg_left de (by norm_num [pStar] : 0≤(pStar:ℝ))]

end
end DiskCovering.N26.Lower.Residual.Star

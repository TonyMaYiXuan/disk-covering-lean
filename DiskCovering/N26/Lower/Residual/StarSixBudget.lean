module

public import DiskCovering.N26.Lower.Residual.StarSixCells

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star.Six
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open Geometry.Basic (length length_nonneg length_sq sqNorm vsub)
open Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N26.Lower.Classification DiskCovering.N26.Lower.Minimality Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi.InteriorVoronoiDegree Geometry.Basic.VectorAngle Geometry.Circle.HarmonicCircleMass DiskCovering.N26.Lower.Residual.Star.Envelope
open scoped Classical BigOperators
noncomputable section

variable {D : RadialStrictVoronoiCover 26 workingUpper} (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D))

def Row.mass (r : Row) (z i : Fin D.m) : ℝ :=
  if i∈neighbors D.center z then capMass (r.β:ℝ) (r.γ:ℝ) (length (scaledSite D.center i))
    (length (vsub (scaledSite D.center i) (scaledSite D.center z))) (sqNorm (scaledSite D.center z))
  else 0

def Row.charge (r : Row) (z : Fin D.m) (i : Fin C.cycle.length) : ℝ :=
  r.phi (shellRadius C i)+(r.μ:ℝ)*r.mass (D:=D) z (C.cycle.vertex i)

theorem mass_lower (r : Row) (hp : r.positive) {z : Fin D.m} (hz : deepSites D.center={z})
    (near : neighbors D.center z⊆Finset.univ.image C.cycle.vertex)
    (hx : length (scaledSite D.center z)∈Set.Icc (r.lo:ℝ) (r.hi:ℝ)) :
    Real.pi≤∑ i : Fin C.cycle.length,r.mass (D:=D) z (C.cycle.vertex i) := by
  have zin : z∈deepSites D.center := by rw [hz]; simp
  have gpos : (0:ℝ)<r.γ := by exact_mod_cast hp.2.2.2.1
  have hpos := (length_nonneg _).trans hx.2
  have sq : sqNorm (scaledSite D.center z)≤(r.hi:ℝ)^2 := by
    rw [←length_sq]; nlinarith only [mul_self_le_mul_self (length_nonneg _) hx.2]
  have pad : 0≤1-(r.γ:ℝ)*(r.hi:ℝ)^2-(r.β:ℝ)^2/(8*(r.γ:ℝ)) := by exact_mod_cast hp.2.2.2.2.2.2.2
  let x := minimumPoint (r.β:ℝ) (r.γ:ℝ) (r.hi:ℝ)
  have sumsq : 0≤(2*(r.γ:ℝ))*(x+(r.β:ℝ)/(4*(r.γ:ℝ)))^2 := by positivity
  have density : 0≤densityMinimum (r.β:ℝ) (r.γ:ℝ) (r.hi:ℝ) := by
    have alg : 2*(r.γ:ℝ)*(x+(r.β:ℝ)/(4*(r.γ:ℝ)))^2 =
        2*(r.γ:ℝ)*x^2+(r.β:ℝ)*x+(r.β:ℝ)^2/(8*(r.γ:ℝ)) := by
      field_simp [gpos.ne']; ring
    change 0≤1-(r.γ:ℝ)*(r.hi:ℝ)^2+(r.β:ℝ)*x+2*(r.γ:ℝ)*x^2
    linarith only [pad,sumsq,alg]
  have budget := neighbor_mass D le_rfl (mem_interiorSites.mp (Finset.mem_sdiff.mp zin).1) gpos hpos sq density
  let S := Finset.univ.image C.cycle.vertex
  have trim : (∑ i∈S,r.mass (D:=D) z i)=∑ i∈neighbors D.center z,r.mass (D:=D) z i := by
    symm
    exact Finset.sum_subset near (by intro i _ out; simp [Row.mass,out])
  rw [Finset.sum_image C.cycle.vertex_injective.injOn] at trim
  rw [trim]
  have eq : (∑ i∈neighbors D.center z,r.mass (D:=D) z i)=
      ∑ i∈neighbors D.center z,capMass (r.β:ℝ) (r.γ:ℝ) (length (scaledSite D.center i))
        (length (vsub (scaledSite D.center i) (scaledSite D.center z))) (sqNorm (scaledSite D.center z)) :=
    Finset.sum_congr rfl (fun i hi => ite_eq_left hi)
  rw [eq]
  exact budget

theorem test_parts {z : Fin D.m} (hz : deepSites D.center={z})
    (shell : Finset.univ.image C.cycle.vertex=shellSites D.center) (j : Fin 4) :
    Real.pi≤(∑ o : Fin D.B,testAperture (radii j:ℝ) (ownerRadius (D:=D) o))+
      (∑ i : Fin C.cycle.length,testAperture (radii j:ℝ) (shellRadius C i)) := by
  have Rpos : (1:ℝ)<radii j := by exact_mod_cast (radius_admissible j).1
  have low : (27/10:ℝ)≤radii j := by
    have cast := (Rat.cast_le (K:=ℝ)).2 (radius_admissible j).2.1
    simpa only [Rat.cast_div,Rat.cast_ofNat] using cast
  have high : (radii j:ℝ)≤3 := by exact_mod_cast (radius_admissible j).2.2
  have test := test_circle D le_rfl Rpos
    ((mul_le_mul_of_nonneg_left high workingUpper_pos.le).trans (by norm_num [workingUpper]))
  rw [site_sum C hz shell] at test
  let x := length (scaledSite D.center z)
  have small : x≤(E:ℝ) := (deep_radius D le_rfl hz).trans (by norm_num [E,workingUpper])
  have zero : testAperture (radii j:ℝ) x=0 := by
    unfold testAperture
    split_ifs with e
    · rfl
    · apply Real.arccos_of_one_le
      have pos : 0<x := lt_of_le_of_ne (length_nonneg _) (Ne.symm e)
      apply (le_div_iff₀ (by positivity)).2
      have gap : (1:ℝ)≤(radii j:ℝ)-x := by norm_num [E] at small; linarith only [small,low]
      nlinarith only [mul_self_le_mul_self zero_le_one gap]
  unfold ownerRadius shellRadius
  simpa only [show testAperture (radii j:ℝ) (length (scaledSite D.center z))=0 from zero,add_zero] using test

theorem all_lower (r : Row) (hp : r.positive) {z : Fin D.m} (hz : deepSites D.center={z})
    (shell : Finset.univ.image C.cycle.vertex=shellSites D.center)
    (near : neighbors D.center z⊆Finset.univ.image C.cycle.vertex)
    (hx : length (scaledSite D.center z)∈Set.Icc (r.lo:ℝ) (r.hi:ℝ)) :
    Real.pi*((r.p:ℝ)+(r.μ:ℝ)+∑ i,(r.w i:ℝ))≤
      (∑ o : Fin D.B,r.owner (ownerRadius (D:=D) o))+(∑ i,r.charge C z i) := by
  have own := mul_le_mul_of_nonneg_left (outer_apertures (D:=D)) (by exact_mod_cast hp.2.2.2.2.1 : (0:ℝ)≤r.p)
  have star := mul_le_mul_of_nonneg_left (mass_lower C r hp hz near hx)
    (by exact_mod_cast hp.2.2.2.2.2.1 : (0:ℝ)≤r.μ)
  have rings := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (test_parts C hz shell i) (by exact_mod_cast hp.2.2.2.2.2.2.1 i : (0:ℝ)≤r.w i))
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum] at rings
  rw [←Finset.sum_mul,Finset.sum_comm (f:=fun (j : Fin 4) (o : Fin D.B) =>
    (r.w j:ℝ)*testAperture (radii j:ℝ) (ownerRadius (D:=D) o)),
    Finset.sum_comm (f:=fun (j : Fin 4) (i : Fin C.cycle.length) =>
    (r.w j:ℝ)*testAperture (radii j:ℝ) (shellRadius C i))] at rings
  change (∑ i,(r.w i:ℝ))*Real.pi≤(∑ o,r.phi (ownerRadius (D:=D) o))+(∑ i,r.phi (shellRadius C i)) at rings
  simp only [Row.owner,Row.charge,Finset.sum_add_distrib,←Finset.mul_sum]
  linarith only [own,star,rings]

end
end DiskCovering.N26.Lower.Residual.Star.Six

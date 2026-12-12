module

public import DiskCovering.N30.Lower.Classification.TwoFanSupportRoles
meta import DiskCovering.N30.Lower.Classification.TwoFanSupportRoles

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanFootprints
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N30.Lower.Classification.PhysicalRim
open scoped BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem half_cap (hU : D.rho<upperRadius) (k : Fin D.B) : D.halfArc k≤0.219806 := by
  have hc : Exact.Interval.RationalTrig.checkSinRadian (219806/1000000) (218039433/1000000000) 1=true :=
    by native_decide
  have hs := (Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ hc).1
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at hs
  by_contra! h
  have hm := Real.sin_le_sin_of_le_of_le_pi_div_two (show -(Real.pi/2)≤0.219806 by linarith [Real.pi_pos])
    (show D.halfArc k≤Real.pi/2 by linarith [D.halfArc_lt_pi_div_six k,Real.pi_pos]) h.le
  have hu : upperRadius < (218039433/1000000000:ℝ) := by norm_num [upperRadius,upperRadiusQ]
  linarith only [hs,hm,D.halfArc_sine_le k,hU,hu]

theorem outer_root (hU : D.rho<upperRadius) (k : Fin D.B) :
    (Real.cos (D.halfArc k)-Real.sqrt (upperRadius^2-(Real.sin (D.halfArc k))^2))/upperRadius ≤
      length (D.center (D.boundary.owner k))/upperRadius := by
  have h := DiskCovering.Geometry.Circle.ArcOwnerRadius.owner_length_of_endpoints (D.anchor_rods k).1 (D.anchor_rods k).2
  change Real.cos (D.halfArc k)-Real.sqrt (D.rho^2-(Real.sin (D.halfArc k))^2)≤_ at h
  have hru := pow_le_pow_left₀ D.radius_nonneg hU.le 2
  have hm := Real.sqrt_le_sqrt (sub_le_sub_right hru ((Real.sin (D.halfArc k))^2))
  exact div_le_div_of_nonneg_right (by linarith only [h,hm]) (by norm_num [upperRadius,upperRadiusQ])

theorem owner_quadratic (hU : D.rho<upperRadius) (k : Fin D.B) :
    1-upperRadius+8*upperRadius*(D.halfArc k)^2≤length (D.center (D.boundary.owner k)) := by
  let a := D.halfArc k
  have ha : 0≤a := (D.halfArc_pos k).le
  have ha' : a≤0.221 := DiskCovering.N30.Lower.Classification.EightRim.arc_cap D hU k
  have hs := Real.sin_ge_sub_cube ha
  have hsq := pow_le_pow_left₀ ha ha' 2
  have hlin : 0.991*a≤Real.sin a := by
    nlinarith only [hs,ha,mul_nonneg ha (sub_nonneg.mpr hsq)]
  have hsin := pow_le_pow_left₀ (show 0≤0.991*a by linarith) hlin 2
  have hsinU := pow_le_pow_left₀ (show 0≤Real.sin a by linarith)
    ((D.halfArc_sine_le k).trans hU.le) 2
  let t := Real.sqrt (upperRadius^2-(Real.sin a)^2)
  have ht : t^2=upperRadius^2-(Real.sin a)^2 := Real.sq_sqrt (sub_nonneg.mpr hsinU)
  have hh := outer_root D hU k
  have hr : 0<upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have hbase : Real.cos a-t ≤ length (D.center (D.boundary.owner k)) :=
    (div_le_div_iff_of_pos_right hr).mp hh
  have hcos := Real.one_sub_sq_div_two_le_cos (x:=a)
  have hnear := sq_nonneg (upperRadius-t)
  change 1-upperRadius+8*upperRadius*a^2≤_
  norm_num only [upperRadius,upperRadiusQ,Rat.cast_div,Rat.cast_ofNat] at ht hnear ⊢
  nlinarith only [ht,hnear,hbase,hcos,hsin,sq_nonneg a]

def owner {Q : Finset (Fin D.m)} (P : Data D.center Q) (i : Fin P.size) : Fin D.B :=
  (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.ownerIndex D.boundary) ⟨P.support i,P.support_outer i⟩

theorem owner_id {Q : Finset (Fin D.m)} (P : Data D.center Q) (i : Fin P.size) :
    D.boundary.owner (owner D P i)=P.support i := (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.owner_ownerIndex D.boundary) _

theorem witness_radial {Q : Finset (Fin D.m)} (P : Data D.center Q) (i : Fin P.size) :
    length (D.center (D.boundary.owner (owner D P i)))-D.rho ≤ length (carrier P i) := by
  rw [owner_id]
  have h := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le
    D.radius_nonneg (carrier_rods D P i).2.2
  have ht := length_vsub_triangle (D.center (P.support i)) (carrier P i) (0,0)
  rw [DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero (D.center (P.support i)),
    DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero (carrier P i),
    length_vsub_swap (D.center (P.support i)) (carrier P i)] at ht
  change length (vsub (carrier P i) (D.center (P.support i)))≤D.rho at h
  linarith only [h,ht]

theorem witness_quadratic {Q : Finset (Fin D.m)} (hU : D.rho<upperRadius)
    (P : Data D.center Q) (i : Fin P.size) :
    1-2*upperRadius+8*upperRadius*(D.halfArc (owner D P i))^2≤length (carrier P i) := by
  linarith only [owner_quadratic D hU (owner D P i),witness_radial D P i,hU]

/-- The actual owned arcs give a shared angular budget for each distinct
support label, including the case of a repeated adjacent support. -/
theorem budget (hU : D.rho<upperRadius) (A : Finset (Fin D.B)) :
    Real.pi-((D.B:ℝ)-A.card)*0.219806 ≤ ∑ i∈A,D.halfArc i := by
  have h := Finset.sum_le_sum (s:=Finset.univ \ A) (fun i _ => half_cap D hU i)
  have he := Finset.sum_sdiff (s₁:=A) (s₂:=Finset.univ) (f:=D.halfArc) (Finset.subset_univ A)
  rw [D.halfArc_sum] at he
  rw [Finset.sum_const,Finset.card_sdiff_of_subset (Finset.subset_univ A),Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub (by simpa using Finset.card_le_univ A)] at h
  linarith only [h,he]

end
end DiskCovering.N30.Lower.Classification.TwoFanFootprints

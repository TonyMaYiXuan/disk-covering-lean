module

public import DiskCovering.N23.Lower.Residual.R2.SingleCapPlacement
public import DiskCovering.N23.Lower.Geometry.SingleCapSpan

@[expose] public section

/-! The actual cluster mass retains every original assigned arc.
The four-fan radial quadratic and the adjacent-pair common witness
therefore apply without choosing a shorter complementary interval. -/
namespace DiskCovering.N23.Lower.Residual.R2.SingleCapWindow
open Root (U U_pos gapCap)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle sqNorm vsmul vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N23.Lower.Residual.R2.SingleCapWindowModel Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section
variable {D : StrictVoronoiCover} {P : D.B15Ear} {F : SingleCapFrame P}

theorem mass_nonneg {adjacent : Bool} (W : SingleCapWindow F adjacent) : 0≤W.mass :=
  Finset.sum_nonneg (fun o _=>((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) o).le)

theorem four_mass_half (W : SingleCapWindow F false) : W.mass≤(1/2 : ℝ) := by
  have h:=Finset.sum_le_sum (fun o (_ : o∈W.cluster)=>(D.arc_lt_gapCap o).le)
  rw [Finset.sum_const,nsmul_eq_mul,W.cluster_card] at h
  norm_num only [Bool.false_eq_true,ite_false,Nat.cast_ofNat] at h
  have hn : 5*(gapCap : ℝ)≤1/2 := by norm_num [gapCap]
  exact h.trans hn

theorem four_mass_lt (W : SingleCapWindow F false) : W.mass<(27/100 : ℝ) := by
  have hquad:=D.fan_arc_mass_shallow_quadratic F.outside (F.rimIndex (focus W.rev))
  change 1+_ ^2-2*_ *Real.cos (Real.pi*W.mass)≤(3*D.rho)^2 at hquad
  have h:=DiskCovering.N23.Lower.Geometry.TwoAnchorRadialProfile.span_le_arcsin
    (mul_nonneg (by norm_num : (0 : ℝ)≤3) D.radius_nonneg) ⟨W.mass_nonneg,W.four_mass_half⟩ hquad
  exact h.trans_lt D.arcsin_three_radius_lt

theorem four_height (W : SingleCapWindow F false) (hδ : (263/1000 : ℝ)≤W.mass) :
    DiskCovering.N23.Lower.Geometry.TallFanPhase.tall*U≤length (D.center (D.centralBoundary.vertex (F.rimIndex (focus W.rev)))) := by
  have hquad:=D.fan_arc_mass_shallow_quadratic_upper F.outside (F.rimIndex (focus W.rev))
  change 1+_ ^2-2*_ *Real.cos (Real.pi*W.mass)≤(3*U)^2 at hquad
  exact (DiskCovering.N23.Lower.Geometry.SingleCapSpan.four_tall ⟨hδ,W.four_mass_half⟩ hquad).le

theorem adjacent_mass_omega (W : SingleCapWindow F true) :
    W.mass≤DiskCovering.N23.Lower.Geometry.AdjacentFanEnvelope.value (W.arc 2) := by
  let i:=F.rimIndex (start W.rev)
  let w:=D.adjacentFanWitness i
  have hindex : W.index 2=start W.rev := middle W.rev
  have hrad : U*(radialT U (W.arc 2)-1)≤length w := by
    have h:=D.support_witness_shadow_radius_at i (F.arcAt_radial (start W.rev))
    simpa only [arc,hindex,w,i,adjacentFanWitness] using h
  have ht:=DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial (W.arc_physical 2)
  have hw : 0<length w := (mul_pos U_pos
    (show 0<radialT U (W.arc 2)-1 by linarith only [ht.2.2.1])).trans_le hrad
  have hK : ∀ o∈W.cluster,∀ t∈Set.Icc (D.boundary.turns o.castSucc) (D.boundary.turns o.succ),
      DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap (DiskCovering.Geometry.CentralPatch.DiskRayCone.center w)
        (DiskCovering.Geometry.Circle.CircleDiskCapacity.width 1 (4*U) (length w)) t := by
    intro o ho t ht
    have hsqCell:=cell_distance_le D.covering (D.owns_closed_arc o t ht)
    change sqNorm (vsub (boundaryPoint t) (D.center (D.boundary.owner o)))≤D.rho^2 at hsqCell
    have hcell:=length_le_of_sq_le D.radius_nonneg hsqCell
    have hnear:=D.adjacentFanOwners_close F.outside i o ho
    have htri:=length_vsub_triangle (boundaryPoint t)
      (D.center (D.boundary.owner o)) w
    have hlen : length (vsub (boundaryPoint t) w)≤4*U := by
      change length (vsub (D.center (D.boundary.owner o)) w)≤3*D.rho at hnear
      linarith only [hcell,hnear,htri,D.rho_lt]
    have hsq : sqDist (boundaryPoint t) w≤(4*U)^2 := by
      have h:=(sq_le_sq₀ (length_nonneg _) (mul_nonneg (by norm_num : (0 : ℝ)≤4) U_pos.le)).mpr hlen
      change sqNorm (vsub (boundaryPoint t) w)≤(4*U)^2
      simpa only [length_sq] using h
    apply DiskCovering.Geometry.Circle.CircleDiskCapacity.disk_footprint (by norm_num) hw
    simpa only [vsmul,one_mul] using hsq
  have h:=D.assigned_arc_mass_le_cap_width W.cluster (DiskCovering.Geometry.CentralPatch.DiskRayCone.center w)
    (DiskCovering.Geometry.Circle.CircleDiskCapacity.width 1 (4*U) (length w))
    (DiskCovering.Geometry.CentralPatch.DiskRayCone.center_mem _) (DiskCovering.Geometry.Circle.CircleDiskCapacity.width_mem _ _ _) hK
  exact h.trans (DiskCovering.N23.Lower.Geometry.AdjacentFanEnvelope.width_four_le (W.arc_physical 2) hrad)

theorem adjacent_mass_le (W : SingleCapWindow F true) : W.mass≤(21/50 : ℝ) :=
  W.adjacent_mass_omega.trans (DiskCovering.N23.Lower.Geometry.SingleCapSpan.omega_le (W.arc_physical 2))

end
end DiskCovering.N23.Lower.Residual.R2.SingleCapWindow

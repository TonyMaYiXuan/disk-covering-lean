module

public import DiskCovering.N23.Lower.R1.EightWheelFanSwitch
public import DiskCovering.N23.Lower.Geometry.FanSwitchFlankingCheck
public import DiskCovering.N23.Lower.Geometry.FanSwitchFlankingCoverage
public import DiskCovering.N23.Lower.Geometry.FanSwitchMergedCheck
public import DiskCovering.N23.Lower.Geometry.FanSwitchMergedSound

@[expose] public section

/-! The two fans flanking the unique zero fan share one original owner.
Their external normal faces are priced separately, but the inner two
signed turns are merged through that same owner and the same endpoints.
The endpoint-radius product selects one of the six prescribed NN rows. -/
namespace DiskCovering.N23.R1.UncappedSource.Data

open Classification Classification.StrictVoronoiCover UnitDiskVoronoi SupportCapacity
open OriginEarStar Geometry Geometry.FanSwitchPriceCertificate SupportCapacityGeometry
open scoped BigOperators Classical
noncomputable section

variable {D : StrictVoronoiCover} (P : UncappedSource.Data D) (S : OriginStar D)

include S in
theorem eight_wheel_flanking_three_excludes (hd : D.rootDegree = 8)
    (z : Fin 8) (hz : P.fan z = 0)
    (hp : P.fan ((finRotate 8).symm z) = 3)
    (hn : P.fan (finRotate 8 z) = 3) : False := by
  let l := (finRotate 8).symm z
  let r := finRotate 8 z
  let ll := (finRotate 8).symm l
  have hm := hd.trans P.shell_card.symm
  obtain ⟨j,hjl,hju⟩ := FanSwitchFlankingCoverage.radius_cover
    (D.wheel_radius_mem S P.deep hm (P.rimIndex l))
  obtain ⟨k,hkl,hku⟩ := FanSwitchFlankingCoverage.radius_cover
    (D.wheel_radius_mem S P.deep hm (P.rimIndex r))
  let L := FanSwitchFlankingData.row j
  let R := FanSwitchFlankingData.row k
  have hLc : L.check = true := FanSwitchFlankingCheck.row_checked j
  have hRc : R.check = true := FanSwitchFlankingCheck.row_checked k
  have hLb : FanBandCertificate.check L.radius = true := (Bool.and_eq_true_iff.mp hLc).1
  have hRb : FanBandCertificate.check R.radius = true := (Bool.and_eq_true_iff.mp hRc).1
  have hLg := D.actual_three_fan_band hLb P.boundary P.outside P.caps (P.rimIndex l) hp hju
  have hRg := D.actual_three_fan_band hRb P.boundary P.outside P.caps (P.rimIndex r) hn hku
  have hLratio := D.normal_endpoint_band_ratio S hLb P.deep hm (P.rimIndex l) hjl
  have hRratio := D.normal_endpoint_band_ratio S hRb P.deep hm (P.rimIndex r) hkl
  have hsame := P.zero_support z hz
  have hprevR : VoronoiAnnulusLink.previous D.centralBoundary (P.rimIndex r) = P.rimIndex z := by
    rw [P.rimIndex_previous,show (finRotate 8).symm r = z from
      (finRotate 8).symm_apply_apply z]
  have hleft :
      edgeView D S (P.wheelFace S hd ll).val-(eta : ℝ)*edgePhase D S (P.wheelFace S hd ll).val+
      (price : ℝ)*D.threeFanArc P.outside (P.rimIndex l)-
        (L.weight : ℝ)*D.arc (D.supportOwner (P.rimIndex z)) < (L.limit : ℝ) := by
    have hc := normal_capacity D S (P.wheelFace S hd ll)
    rw [wheelFace,wheelNormalFace_index] at hc
    have he := D.three_step_arc_decomposition P.outside (P.rimIndex l) hp
    rw [show D.supportOwner (P.rimIndex l) = D.supportOwner (P.rimIndex z) from hsame] at he
    have ht := Flanking.bound hLc
      (D.physical_arc (D.supportOwner (VoronoiAnnulusLink.previous D.centralBoundary (P.rimIndex l))))
      (edgePhase_mem D S (wheelNormalFace D S P.deep hm
        (VoronoiAnnulusLink.previous D.centralBoundary (P.rimIndex l))).val)
      (by simpa only [P.rimIndex_previous,ll] using hc)
      hLratio.1 hLg.1 hLg.2 he
    simpa only [wheelFace,P.rimIndex_previous,ll] using ht
  have hright :
      edgeView D S (P.wheelFace S hd r).val-(eta : ℝ)*edgePhase D S (P.wheelFace S hd r).val+
      (price : ℝ)*D.threeFanArc P.outside (P.rimIndex r)-
        (R.weight : ℝ)*D.arc (D.supportOwner (P.rimIndex z)) < (R.limit : ℝ) := by
    have hc := normal_capacity D S (P.wheelFace S hd r)
    rw [wheelFace,wheelNormalFace_index] at hc
    have he := D.three_step_arc_decomposition P.outside (P.rimIndex r) hn
    rw [hprevR] at he
    have he' : D.arc (D.supportOwner (P.rimIndex r))+
        D.arc (D.supportOwner (P.rimIndex z))+D.threeStepInternalArc P.outside (P.rimIndex r) hn =
          D.threeFanArc P.outside (P.rimIndex r) := by linarith only [he]
    exact Flanking.bound hRc (D.physical_arc (D.supportOwner (P.rimIndex r)))
      (edgePhase_mem D S (P.wheelFace S hd r).val) hc hRratio.2 hRg.1 hRg.2 he'
  let M := FanSwitchMergedData.row (FanSwitchFlankingData.group j) (FanSwitchFlankingData.group k)
  have hMc : FanSwitchMergedCertificate.check M FanSwitchCommonData.normal.intercept = true :=
    FanSwitchMergedCheck.row_checked _ _
  have hM := FanSwitchMergedCheck.row_groups
    (FanSwitchFlankingData.group j) (FanSwitchFlankingData.group k)
  have hJ := FanSwitchFlankingCheck.row_group j
  have hK := FanSwitchFlankingCheck.row_group k
  have hweights : (M.weight : ℝ) = (L.weight : ℝ)+(R.weight : ℝ) := by
    exact_mod_cast (show M.weight = L.weight+R.weight by rw [hM.2.1,hJ.2.1,hK.2.1])
  have hlimits : (M.limit : ℝ) = (L.limit : ℝ)+(R.limit : ℝ) := by
    exact_mod_cast (show M.limit = L.limit+R.limit by rw [hM.2.2,hJ.2.2,hK.2.2])
  let Q := P.zeroPair S hd z hz
  have hfirst : Q.first = D.center (D.centralBoundary.vertex (P.rimIndex l)) :=
    P.zeroPair_first S hd z hz
  have hlast : Q.last = D.center (D.centralBoundary.vertex (P.rimIndex r)) :=
    P.zeroPair_last S hd z hz
  have hprod : U^2*(M.product : ℝ) ≤ length Q.first*length Q.last := by
    have hg0 : ∀ t : Fin 3, (0 : ℚ) ≤ FanSwitchGroups.lower t := by decide +kernel
    have ha0 : (0 : ℝ) ≤ FanSwitchGroups.lower (FanSwitchFlankingData.group j) := by
      exact_mod_cast hg0 (FanSwitchFlankingData.group j)
    have hb0 : (0 : ℝ) ≤ FanSwitchGroups.lower (FanSwitchFlankingData.group k) := by
      exact_mod_cast hg0 (FanSwitchFlankingData.group k)
    have ha : (FanSwitchGroups.lower (FanSwitchFlankingData.group j) : ℝ) ≤ length Q.first/U := by
      rw [hfirst]
      have hcast : (FanSwitchGroups.lower (FanSwitchFlankingData.group j) : ℝ) ≤
          (L.radius.lower : ℝ) := by exact_mod_cast hJ.1
      exact hcast.trans hjl
    have hb : (FanSwitchGroups.lower (FanSwitchFlankingData.group k) : ℝ) ≤ length Q.last/U := by
      rw [hlast]
      have hcast : (FanSwitchGroups.lower (FanSwitchFlankingData.group k) : ℝ) ≤
          (R.radius.lower : ℝ) := by exact_mod_cast hK.1
      exact hcast.trans hkl
    have ha' := (le_div_iff₀ U_pos).mp ha
    have hb' := (le_div_iff₀ U_pos).mp hb
    have h := mul_le_mul ha' hb' (mul_nonneg hb0 U_pos.le) (length_nonneg Q.first)
    have hprodEq : (M.product : ℝ) =
        (FanSwitchGroups.lower (FanSwitchFlankingData.group j) : ℝ)*
        (FanSwitchGroups.lower (FanSwitchFlankingData.group k) : ℝ) := by exact_mod_cast hM.1
    rw [hprodEq]
    nlinarith only [h]
  have hO : 3*U ≤ length Q.outer := by
    nlinarith only [Q.owner_radius,Q.radial_gt_three,U_pos]
  have hrat := FanSwitchMergedCertificate.phase_ratio hMc hO
    Q.first_in_owner_disk Q.last_in_owner_disk hprod
  have hqpos : (0 : ℝ) ≤ M.ratio := by
    exact_mod_cast (FanSwitchMergedCertificate.facts hMc).2.1.le
  have hturn : edgeTurn D S Q.left.val+edgeTurn D S Q.right.val ≤ viewShare Q.first Q.last := by
    rw [Q.turn_telescope]
    exact (le_abs_self _).trans_eq (SignedAngle.abs_turn _ _)
  have hratio : (M.ratio : ℝ)*(edgeTurn D S Q.left.val+edgeTurn D S Q.right.val) ≤
      edgePhase D S Q.left.val+edgePhase D S Q.right.val := by
    have h := mul_le_mul_of_nonneg_left hturn hqpos
    have hp' := Q.delta_le_phases
    change Q.delta ≤ _ at hp'
    change (M.ratio : ℝ)*viewShare Q.first Q.last ≤ 2*Q.delta at hrat
    linarith only [h,hrat,hp']
  have hnet := Q.net_bound (RepeatedNormalPointCertificate.eta_mem
    (FanSwitchMergedCertificate.point_checked hMc))
  have hdemand := P.flanking_demand S hd z hz hp hn
  have harc : Q.arc = D.arc (D.supportOwner (P.rimIndex z)) := P.zeroPair_arc S hd z hz
  apply FanSwitchMergedCertificate.excludes hMc Q.physical_arc hnet hratio
  rw [harc,hweights,hlimits]
  change 1 ≤ 2*(eta : ℝ)+(price : ℝ)*(3*(gapCap : ℝ)-1)+
    4*(FanSwitchCommonData.normal.intercept : ℝ)+((L.limit : ℝ)+(R.limit : ℝ))+
    ((edgeTurn D S (P.wheelFace S hd l).val+edgeTurn D S (P.wheelFace S hd z).val)-
      (eta : ℝ)*(edgePhase D S (P.wheelFace S hd l).val+
        edgePhase D S (P.wheelFace S hd z).val))+
    ((L.weight : ℝ)+(R.weight : ℝ)-(price : ℝ))*D.arc (D.supportOwner (P.rimIndex z))
  simp only [wheelNet,eta,price,Rat.cast_div,Rat.cast_ofNat,l,r,ll] at hleft hright hdemand ⊢
  nlinarith only [hdemand,hleft,hright]

end
end DiskCovering.N23.R1.UncappedSource.Data

module

public import DiskCovering.N23.Lower.R1.FanSwitchDemand
public import DiskCovering.N23.Lower.Geometry.FanSwitchPriceSound
public import DiskCovering.N23.Lower.Geometry.FanSwitchNonAdjacentCheck
public import DiskCovering.N23.Lower.Geometry.FanSwitchNonAdjacentCoverage

@[expose] public section

/-! The first fan-switch conclusion is on the original strict cover:
every three-step fan in a repeated eight-wheel touches the unique zero
fan. The finite rows are only scalar gates on its actual radius band. -/
namespace DiskCovering.N23.R1.UncappedSource.Data

open Classification Classification.StrictVoronoiCover UnitDiskVoronoi SupportCapacity
open OriginEarStar Geometry Geometry.FanSwitchPriceCertificate
open scoped BigOperators Classical
noncomputable section

variable {D : StrictVoronoiCover} (P : UncappedSource.Data D) (S : OriginStar D)

include S in
theorem eight_wheel_nonadjacent_three_excludes (hd : D.rootDegree = 8)
    (z i : Fin 8) (hz : P.fan z = 0) (hi : P.fan i = 3)
    (hp : i ≠ (finRotate 8).symm z) (hn : i ≠ finRotate 8 z) : False := by
  have hm := hd.trans P.shell_card.symm
  obtain ⟨j,hlo,hup⟩ := FanSwitchNonAdjacentCoverage.radius_cover
    (D.wheel_radius_mem S P.deep hm (P.rimIndex i))
  let d := FanSwitchNonAdjacentData.row j
  have hcheck : d.check FanSwitchCommonData.normal.intercept
      FanSwitchCommonData.repeatedCost = true := FanSwitchNonAdjacentCheck.row_checked j
  have hband : FanBandCertificate.check d.radius = true := by
    exact (Bool.and_eq_true_iff.mp hcheck).1
  have hgeometry := D.actual_three_fan_band hband P.boundary P.outside P.caps
    (P.rimIndex i) hi hup
  have hratio := D.normal_endpoint_band_ratio S hband P.deep hm (P.rimIndex i) hlo
  have hdecomp := D.three_step_arc_decomposition P.outside (P.rimIndex i) hi
  have hleft := normal_capacity D S (P.wheelFace S hd ((finRotate 8).symm i))
  have hright := normal_capacity D S (P.wheelFace S hd i)
  rw [wheelFace,wheelNormalFace_index] at hleft hright
  rw [← P.rimIndex_previous] at hleft
  have hdemand := P.nonadjacent_demand S hd z i hz hi hp hn
  apply NonAdjacent.excludes hcheck
    (D.physical_arc (D.supportOwner (VoronoiAnnulusLink.previous D.centralBoundary (P.rimIndex i))))
    (D.physical_arc (D.supportOwner (P.rimIndex i)))
    (edgePhase_mem D S (wheelNormalFace D S P.deep hm
      (VoronoiAnnulusLink.previous D.centralBoundary (P.rimIndex i))).val)
    (edgePhase_mem D S (wheelNormalFace D S P.deep hm (P.rimIndex i)).val)
    hleft hright hratio.1 hratio.2 hgeometry.1 hgeometry.2 hdecomp
  simpa only [wheelFace,← P.rimIndex_previous,eta,price,Rat.cast_div,Rat.cast_ofNat] using hdemand

include S in
theorem eight_wheel_three_fan_adjacent (hd : D.rootDegree = 8)
    (z i : Fin 8) (hz : P.fan z = 0) (hi : P.fan i = 3) :
    i = (finRotate 8).symm z ∨ i = finRotate 8 z := by
  by_contra h
  push Not at h
  exact P.eight_wheel_nonadjacent_three_excludes S hd z i hz hi h.1 h.2

end
end DiskCovering.N23.R1.UncappedSource.Data

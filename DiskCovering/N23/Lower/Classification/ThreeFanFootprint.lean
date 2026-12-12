module

public import DiskCovering.N23.Lower.Classification.R1ThreeFanLens
public import DiskCovering.N23.Lower.Geometry.FanFootprint

@[expose] public section

/-! The whole four-owner interval of an actual three-step fan is paid
by the radial footprint of that same original shallow center. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (U U_lt_quarter U_pos upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le)

open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity
noncomputable section
variable (D : StrictVoronoiCover)

theorem fan_center_radius_lower (i : Fin D.centralBoundary.size) :
    U < length (D.center (D.centralBoundary.vertex i)) := by
  have h := DiskCovering.Geometry.CentralPatch.CentralBarrier.shell_far D.covering (Finset.mem_inter.mp (D.centralBoundary.vertex_mem i)).2
  linarith only [h,D.rho_lt,U_lt_quarter]

theorem center_radius_le_one (i : Fin D.m) : length (D.center i) ≤ 1 := by
  apply length_le_of_sq_le (by norm_num : (0 : ℝ) ≤ 1)
  have h := D.radial_wall i
  nlinarith only [h,sq_nonneg D.rho]

def fanRadialAngle (i : Fin D.centralBoundary.size) : ℝ :=
  Real.arcsin (U/length (D.center (D.centralBoundary.vertex i)))/Real.pi

theorem fan_radial_angle_mem (i : Fin D.centralBoundary.size) :
    D.fanRadialAngle i ∈ DiskCovering.N23.Lower.Geometry.FanFootprint.turnDomain :=
  DiskCovering.N23.Lower.Geometry.FanFootprint.radial_angle_mem (by norm_num [U,upperRadiusQ])
    (D.fan_center_radius_lower i) (D.center_radius_le_one _)

theorem three_fan_arc_le_footprint (hB : D.B=14)
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i=3) :
    D.threeFanArc hq i ≤ DiskCovering.N23.Lower.Geometry.FanFootprint.turn (D.fanRadialAngle i) := by
  let d := length (D.center (D.centralBoundary.vertex i))
  let δ := D.threeFanArc hq i
  have hd : U < d := D.fan_center_radius_lower i
  have hd0 : 0 < d := U_pos.trans hd
  have hδ0 : 0 ≤ δ := D.threeFanArc_nonneg hq i
  have hδ1 : δ < 1/2 := D.threeFanArc_lt_half hq i hi
  have hquad := D.b14_three_fan_shallow_quadratic hB hq hc i hi
  have hcos : (d^2+1-(3*U)^2)/(2*d) ≤ Real.cos (Real.pi*δ) := by
    apply (div_le_iff₀ (show 0 < 2*d by positivity)).mpr
    nlinarith only [hquad]
  have hangle := Real.arccos_le_arccos hcos
  rw [Real.arccos_cos (by positivity) (by nlinarith only [hδ1,Real.pi_pos])] at hangle
  have hwidth : δ ≤ DiskCovering.Geometry.Circle.CircleDiskCapacity.width 1 (3*U) d := by
    unfold DiskCovering.Geometry.Circle.CircleDiskCapacity.width
    norm_num only [one_pow,mul_one]
    exact (le_div_iff₀ Real.pi_pos).mpr (by nlinarith only [hangle])
  exact hwidth.trans (DiskCovering.N23.Lower.Geometry.FanFootprint.width_le_turn (by norm_num [U,upperRadiusQ])
    U_lt_quarter hd (D.center_radius_le_one _))

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover

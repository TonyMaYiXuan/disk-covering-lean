module

public import DiskCovering.N23.Lower.Classification.ThreeFanFootprint
public import DiskCovering.N23.Lower.Classification.SharedEarPortGeometry
public import DiskCovering.N23.Lower.Geometry.SixTwoLongPort

@[expose] public section

/-! Pointwise long-fan bounds on original star charges. Every endpoint
equality, witness and phase belongs to the same StrictVoronoiCover. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open DiskCovering.N23.Lower.Geometry.SharedEarPort DiskCovering.N23.Lower.Geometry.SharedEarShadow
open scoped Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

theorem original_port_ordinary (hz : ShellNeighbors D S) (f : PatchFace D S)
    (hf : ShortPatch D S hz f) (j : Fin 2) :
    originalPort D S hz f j ≤ port (portArc D S hz (f.val,j))-
      (4/125 : ℝ)*(1-Real.sin (Real.pi*edgePhase D S f.val)) :=
  DiskCovering.N23.Lower.Geometry.SixTwoLongPort.ordinary (portArc_mem D S hz (f.val,j))
    (edgePhase_mem D S f.val) (D.support_witness_shadow_radius _)
    (port_original_rods D S hz f hf j).1 (port_original_rods D S hz f hf j).2

theorem original_port_tip (hz : ShellNeighbors D S) (f : PatchFace D S)
    (hf : ShortPatch D S hz f) (j : Fin 2)
    (i : Fin D.centralBoundary.size) (hi : D.centralBoundary.vertex i=earVertex D S f) :
    originalPort D S hz f j ≤ port (portArc D S hz (f.val,j))-
      (44271/50000 : ℝ)*DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal (portArc D S hz (f.val,j))/4+
      (44271/200000 : ℝ)*D.fanRadialAngle i-
      (4/125 : ℝ)*(1-Real.sin (Real.pi*edgePhase D S f.val)) := by
  have hfar : U < length (D.center (earVertex D S f)) := by
    rw [←hi]
    exact D.fan_center_radius_lower i
  have h := DiskCovering.N23.Lower.Geometry.SixTwoLongPort.tip (portArc_mem D S hz (f.val,j))
    (edgePhase_mem D S f.val) (D.support_witness_shadow_radius _)
    (port_original_rods D S hz f hf j).1 (port_original_rods D S hz f hf j).2 hfar
  simpa only [originalPort,fanRadialAngle,radialAngle,hi] using h

theorem original_port_endpoint (hz : ShellNeighbors D S) (f : PatchFace D S)
    (hf : ShortPatch D S hz f) (j : Fin 2)
    (i : Fin D.centralBoundary.size) (hi : D.centralBoundary.vertex i=other f.val j) :
    originalPort D S hz f j ≤ port (portArc D S hz (f.val,j))-
      (44271/50000 : ℝ)*DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal (portArc D S hz (f.val,j))/4+
      (44271/200000 : ℝ)*D.fanRadialAngle i-
      (27/1000 : ℝ)*(1-Real.sin (Real.pi*edgePhase D S f.val))-1/250 := by
  have hb := original_spoke_bounds D S hz (endpoint D S f.val j)
  have h := DiskCovering.N23.Lower.Geometry.SixTwoLongPort.endpoint (portArc_mem D S hz (f.val,j))
    (edgePhase_mem D S f.val) (D.support_witness_shadow_radius _)
    (port_original_rods D S hz f hf j).1 (port_original_rods D S hz f hf j).2 hb.1 hb.2
  simpa only [originalPort,fanRadialAngle,radialAngle,hi] using h

theorem original_normal_endpoint (hz : ShellNeighbors D S) (f : NormalFace D S)
    (i : Fin D.centralBoundary.size) (j k : Fin 2) (hjk : j≠k)
    (hi : D.centralBoundary.vertex i=other f.val j) :
    edgeView D S f.val-(16367/200000 : ℝ)*edgePhase D S f.val ≤
      (8273/10000 : ℝ)*pricedEnvelope .E U (64143/1000000)
        ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (normalIndex D S f.val f.property)))+
      (1727/10000 : ℝ)*(67179/100000 : ℝ)*D.fanRadialAngle i := by
  have hcap := normal_capacity D S f
  rw [edgeView_reorder D S f.val j k hjk] at hcap ⊢
  have h := DiskCovering.N23.Lower.Geometry.SixTwoLongPrice.normal_at_endpoint
    (D.physical_arc _) (edgePhase_mem D S f.val)
    (original_spoke_bounds D S hz (endpoint D S f.val j)).1 hcap
    (chord_phase_reorder D S f.val j k hjk)
  simp only [fanRadialAngle,hi]
  exact h

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar

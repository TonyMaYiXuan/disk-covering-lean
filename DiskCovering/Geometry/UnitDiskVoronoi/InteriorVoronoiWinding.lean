module

public import DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiAngularCycle
public import DiskCovering.Geometry.Rod.CycleWindingTransport

@[expose] public section

namespace DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Basic (blend cross length vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open Rod.AngularHolonomy Basic.VectorAngle Rod.FiniteDirectedCycles FiniteComplex.FiniteDirectedCycles
open scoped BigOperators
noncomputable section

namespace RadialStrictVoronoiCover
open DiskCovering.Geometry.Basic (blend cross length vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Radial.RadialStrictVoronoiCover (center m)

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem IIIboundary_avoids_inner_point (e : Fin D.m × Fin D.m)
    (he : e ∈ (IIIboundary D)) {z : Point} (hz : length z < 1-3*D.rho) :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      blend t (D.center e.1) (D.center e.2) ≠ z := by
  intro t ht0 ht1 htz
  have h := (IIIboundary_distance_lower D) e he ht0 ht1
  rw [htz] at h
  exact not_lt_of_ge h hz

def cycleAngularSum (c : SimpleCycle (IIIboundary D)) (z : Point) : ℝ :=
  ∑ i : Fin c.length, (edgeAngle D) z (c.vertex i) (c.vertex (finRotate c.length i))

theorem cycle_avoids_edges (c : SimpleCycle (IIIboundary D))
    {z : Point} (hz : length z < 1-3*D.rho) :
    Rod.CycleWindingTransport.AvoidsEdges (fun i => D.center (c.vertex i)) z :=
  fun i => (IIIboundary_avoids_inner_point D) _ (c.edge_mem i) hz

theorem cycle_relative_nonzero (c : SimpleCycle (IIIboundary D))
    {z : Point} (hz : length z < 1-3*D.rho) (i : Fin c.length) :
    0 < length (vsub (D.center (c.vertex i)) z) :=
  Rod.CycleWindingTransport.ray_length_pos ((cycle_avoids_edges D) c hz) i

theorem cycle_collinear_angle_zero (c : SimpleCycle (IIIboundary D))
    {z : Point} (hz : length z < 1-3*D.rho) (i : Fin c.length)
    (hc : cross (vsub (D.center (c.vertex i)) z)
      (vsub (D.center (c.vertex (finRotate c.length i))) z)=0) :
    angle (vsub (D.center (c.vertex i)) z)
      (vsub (D.center (c.vertex (finRotate c.length i))) z)=0 :=
  Rod.CycleWindingTransport.collinear_angle_zero ((cycle_avoids_edges D) c hz) i hc

namespace ActualAngularCycle
open DiskCovering.Geometry.Basic (length vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Radial.RadialStrictVoronoiCover (center)

variable {D : RadialStrictVoronoiCover n R} (C : (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D))
    (hthird : D.rho < 1 / 3)

include hthird in
theorem anchor_inner_of_third : length C.anchor < 1-3*D.rho := by
  have h := C.anchor_generic.1
  dsimp [coreRadius] at h
  linarith [hthird]

include hthird in
theorem origin_angular_lower_of_third :
    2*Real.pi ≤ (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.cycleAngularSum D) C.cycle (0,0) :=
  Rod.CycleWindingTransport.two_pi_le_at_origin (C.anchor_inner_of_third hthird)
    (fun _ hz => (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.cycle_avoids_edges D) C.cycle hz) C.positive_angular_increment

include hthird in
theorem origin_angular_lower_explicit_of_third :
    2*Real.pi ≤ ∑ i : Fin C.cycle.length,
      signedAngle (D.center (C.cycle.vertex i))
        (D.center (C.cycle.vertex (finRotate C.cycle.length i))) := by
  simpa [cycleAngularSum, edgeAngle, vsub] using C.origin_angular_lower_of_third hthird

end ActualAngularCycle
end RadialStrictVoronoiCover

end
end DiskCovering.Geometry.UnitDiskVoronoi

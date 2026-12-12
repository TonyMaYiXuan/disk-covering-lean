module

public import DiskCovering.N6.Lower.Classification.Boundary.BoundaryArcBounds
public import DiskCovering.N6.Lower.Classification.Star.StarProjection
public import DiskCovering.Geometry.Radial.RadialWheelTransport

@[expose] public section

/-!
Actual six-cycle arc lengths and the projection from one genuine Voronoi
face witness.  Each application uses both endpoints of the same owner's
real responsibility arc and the same physical site.
-/

namespace DiskCovering.N6.Lower.Classification.Star.StarCycle
open DiskCovering.N6.Lower.Classification.Boundary (actual_boundary_cycle_arc_lt_four_twentyfirsts)
open Root (radius)
open Geometry.Basic (dot sqNorm)
open Geometry.UnitDiskVoronoi (cell_distance_le)

open Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryRegularity
open Geometry.Radial.UnitDiskVoronoi.RadialWheelTransport
open Geometry.Wheel.WheelTriangleGeometry

noncomputable section

theorem actual_arc_le_asin {centers : Fin 6 → Point}
    (h : NormalizedCover centers radius) (C : BoundaryCycle centers)
    (i : Fin C.count) : C.halfArc i ≤ Real.arcsin radius := by
  have hspan := actual_boundary_cycle_arc_lt_four_twentyfirsts h C i
  have hnonneg := C.arc_span_pos i
  have hsine := boundary_arc_sine_le h.covering (C.owner i)
    (sub_nonneg.mp hnonneg.le) (by linarith :
      C.turns i.succ - C.turns i.castSucc ≤ 1/2)
    (C.arc_endpoints i).1 (C.arc_endpoints i).2
  have hsine' : Real.sin (C.halfArc i) ≤ radius := by
    simpa [Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.halfArc] using hsine
  have hhalf : C.halfArc i ≤ Real.pi/2 := by
    have hprod := mul_lt_mul_of_pos_left hspan Real.pi_pos
    dsimp [Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.halfArc]
    nlinarith [Real.pi_pos, hprod]
  have hm := Real.arcsin_le_arcsin hsine'
  rw [Real.arcsin_sin (by linarith [C.halfArc_pos i, Real.pi_pos]) hhalf] at hm
  exact hm

theorem face_arc_projection {centers : Fin 6 → Point}
    (h : NormalizedCover centers radius) (C : BoundaryCycle centers)
    (f : VoronoiFace centers) (i : Fin C.count) (hi : C.owner i ∈ f.val) :
    Real.cos (C.halfArc i) -
      Real.sqrt (radius^2-(Real.sin (C.halfArc i))^2) - radius ≤
        dot f.witness (arcMidpoint C i) := by
  let e := arcMidpoint C i
  have he : sqNorm e = 1 := by
    simpa [e, arcMidpoint] using
      boundaryPoint_sqNorm ((C.turns i.castSucc+C.turns i.succ)/2)
  have hleft := cell_distance_le h.covering (C.arc_endpoints i).1
  have hright := cell_distance_le h.covering (C.arc_endpoints i).2
  have hq := cell_distance_le h.covering
    (f.witness_mem h.no_three_collinear (C.owner i) hi)
  have hp : sqDist (arcPlus e (C.halfArc i)) (centers (C.owner i)) ≤ radius^2 := by
    rw [arc_plus_midpoint (C.turns i.castSucc) (C.turns i.succ)] at hright
    simpa [e, arcMidpoint, Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.halfArc] using hright
  have hm : sqDist (arcMinus e (C.halfArc i)) (centers (C.owner i)) ≤ radius^2 := by
    rw [arc_minus_midpoint (C.turns i.castSucc) (C.turns i.succ)] at hleft
    simpa [e, arcMidpoint, Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.halfArc] using hleft
  simpa [e] using DiskCovering.N6.Lower.Classification.Star.StarProjection.common_point_projection he h.covering.1 hp hm hq

end
end DiskCovering.N6.Lower.Classification.Star.StarCycle

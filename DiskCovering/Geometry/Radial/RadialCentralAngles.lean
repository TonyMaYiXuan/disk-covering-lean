module

public import DiskCovering.Geometry.Radial.RadialCentralCycle
public import DiskCovering.Geometry.Wheel.WheelAngleTransport

@[expose] public section

/-!
The central angular budget from an actual normalized
cover and its actual boundary cycle. No central polygon angle sum, sorted
vertex-angle table, complete radial winding, or prescribed Gram identity is
an input. Actual shared-edge equidistance excludes collinear endpoint rays;
uniqueness of the supporting point on a positive ray separates their cones;
finite sector packing then gives the sufficient bound sum epsilon <= 2*pi.
-/

namespace DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialCentralAngles
open DiskCovering.Geometry.Basic (cross dot length vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialCentralCycle
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open Basic.VectorAngle FiniteComplex.FiniteSectorPacking
open Wheel.WheelAngleTransport
open scoped BigOperators
noncomputable section

def centralAngle {n : ℕ} {centers : Fin n → Point}
    (C : BoundaryCycle centers) (central : Fin n) (i : Fin C.count) : ℝ :=
  angle (vsub (centralVertex C central i) (centers central))
    (vsub (centralVertex C central (C.next i)) (centers central))

theorem central_cross_ne
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R < 1/2)
    (central : Fin n) (hlabels : ∀ j, j ∈ unitBoundaryCells centers ↔ j ≠ central)
    (hnoTriple : NoVoronoiTripleAwayFrom centers central) (i : Fin C.count) :
    cross (vsub (centralVertex C central i) (centers central))
      (vsub (centralVertex C central (C.next i)) (centers central)) ≠ 0 := by
  have hcount := C.seven_le_count h hR
  have hcd : centers central ≠ centers (ringLabel C i) := by
    intro heq
    have hi := h.distinct heq
    exact (owner_ne_central C central hlabels (C.next i)) hi.symm
  have hpq : centralVertex C central i ≠ centralVertex C central (C.next i) := by
    intro heq
    exact C.next_ne_self (by omega) i
      ((centralVertex_injective C h hR central hlabels hnoTriple heq).symm)
  have heq := central_edge_equidistant C h hR central hlabels hnoTriple i
  exact cross_ne_of_shared_equidistance
    (DiskCovering.Geometry.Radial.RadialCapCore.sqDist_pos_of_ne hcd) hpq heq.1 heq.2

theorem central_positiveCones_disjoint
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R < 1/2)
    (central : Fin n) (hlabels : ∀ j, j ∈ unitBoundaryCells centers ↔ j ≠ central)
    (hnoTriple : NoVoronoiTripleAwayFrom centers central) :
    ∀ i j, i ≠ j → ∀ w,
      PositiveCone (vsub (centralVertex C central i) (centers central))
        (vsub (centralVertex C central (C.next i)) (centers central)) w →
      PositiveCone (vsub (centralVertex C central j) (centers central))
        (vsub (centralVertex C central (C.next j)) (centers central)) w → False := by
  intro i j hij
  apply positiveCones_disjoint_of_open_edge_rays
  intro a b s t ha hb hs ht heq
  exact hij (central_open_edge_positive_rays_disjoint C h hR central hlabels hnoTriple
    i j ha.1 ha.2 hb.1 hb.2 hs ht heq)

theorem centralAngle_pos_lt_pi
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R < 1/2)
    (central : Fin n) (hlabels : ∀ j, j ∈ unitBoundaryCells centers ↔ j ≠ central)
    (hnoTriple : NoVoronoiTripleAwayFrom centers central) (i : Fin C.count) :
    0 < centralAngle C central i ∧ centralAngle C central i < Real.pi :=
  angle_pos_lt_pi_of_cross_ne (central_cross_ne C h hR central hlabels hnoTriple i)

/-- The central budget is extracted from the genuine cover geometry. -/
theorem centralAngle_sum_le_two_pi
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R < 1/2)
    (central : Fin n) (hlabels : ∀ j, j ∈ unitBoundaryCells centers ↔ j ≠ central)
    (hnoTriple : NoVoronoiTripleAwayFrom centers central) :
    (∑ i, centralAngle C central i) ≤ 2 * Real.pi := by
  exact angle_sum_le_two_pi C.count_pos
    (fun i => vsub (centralVertex C central i) (centers central))
    (fun i => vsub (centralVertex C central (C.next i)) (centers central))
    (central_cross_ne C h hR central hlabels hnoTriple)
    (central_positiveCones_disjoint C h hR central hlabels hnoTriple)

theorem centralAngle_gram {n : ℕ} {centers : Fin n → Point}
    (C : BoundaryCycle centers) (central : Fin n) (i : Fin C.count) :
    dot (vsub (centralVertex C central i) (centers central))
        (vsub (centralVertex C central (C.next i)) (centers central)) =
      length (vsub (centralVertex C central i) (centers central)) *
        length (vsub (centralVertex C central (C.next i)) (centers central)) *
          Real.cos (centralAngle C central i) := gram _ _

end
end DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialCentralAngles

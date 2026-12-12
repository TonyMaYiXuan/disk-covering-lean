module

public import DiskCovering.Geometry.Radial.RadialOuterOrientation
public import DiskCovering.Geometry.Radial.RadialCentralAngles

@[expose] public section

/-!
the actual normalized wheel to finite point geometry.

Every point is a boundary switch, an actual center, or the central triple
circumcenter already extracted from the same cover. The clockwise index
convention is obtained by an explicit reversal; the unit-circle frame and
arc endpoints are proved by trigonometric identities. No supplied angular
data, drawing, area decomposition, or global lower-bound assertion appears
among the hypotheses.
-/

namespace DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialWheelTransport
open DiskCovering.Geometry.Basic (cross vadd vsmul vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (boundaryPoint boundaryPoint_sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)

open DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialCycleNeighbors
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialCentralCycle
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialCentralAngles
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialOuterOrientation
open Wheel.WheelTriangleGeometry
open Wheel.WheelAngleTransport
open Wheel.FiniteWheelArea
open FiniteComplex.FiniteSectorPacking
open scoped BigOperators

noncomputable section

def reverseIndex {k : ℕ} (i : Fin k) : Fin k := ⟨k-1-i.val,by omega⟩

theorem reverseIndex_involutive {k : ℕ} : Function.Involutive (@reverseIndex k) := by
  intro i
  apply Fin.ext
  dsimp [reverseIndex]
  omega

theorem reverseIndex_bijective {k : ℕ} : Function.Bijective (@reverseIndex k) :=
  reverseIndex_involutive.bijective

def edgeIndex {n : ℕ} {centers : Fin n → Point}
    (C : BoundaryCycle centers) (i : Fin C.count) : Fin C.count :=
  reverseIndex (nextIndex C.count_pos i)

theorem edgeIndex_injective {n : ℕ} {centers : Fin n → Point}
    (C : BoundaryCycle centers) : Function.Injective (edgeIndex C) :=
  reverseIndex_bijective.1.comp (nextIndex_bijective C.count_pos).1

theorem next_edgeIndex {n : ℕ} {centers : Fin n → Point}
    (C : BoundaryCycle centers) (i : Fin C.count) :
    C.next (edgeIndex C i)=reverseIndex i := by
  apply Fin.ext
  change ((C.count-1-((i.val+1)%C.count))+1)%C.count=C.count-1-i.val
  have hi := i.isLt
  have hk := C.count_pos
  by_cases hnext : i.val+1<C.count
  · rw [Nat.mod_eq_of_lt hnext]
    rw [Nat.mod_eq_of_lt (by omega : C.count-1-(i.val+1)+1<C.count)]
    omega
  · have hlast : i.val+1=C.count := by omega
    rw [hlast,Nat.mod_self,Nat.sub_zero,
      show C.count-1+1=C.count by omega,Nat.mod_self]
    omega

def arcMidpoint {n : ℕ} {centers : Fin n → Point}
    (C : BoundaryCycle centers) (i : Fin C.count) : Point :=
  boundaryPoint ((C.turns i.castSucc+C.turns i.succ)/2)

theorem arc_plus_midpoint (lo hi : ℝ) :
    boundaryPoint hi=arcPlus (boundaryPoint ((lo+hi)/2)) (Real.pi*(hi-lo)) := by
  have hangle : 2*Real.pi*hi=2*Real.pi*((lo+hi)/2)+Real.pi*(hi-lo) := by ring
  apply Prod.ext
  · dsimp [boundaryPoint,arcPlus,vadd,vsmul,quarterTurn]
    rw [hangle,Real.cos_add]
    ring
  · dsimp [boundaryPoint,arcPlus,vadd,vsmul,quarterTurn]
    rw [hangle,Real.sin_add]
    ring

theorem arc_minus_midpoint (lo hi : ℝ) :
    boundaryPoint lo=arcMinus (boundaryPoint ((lo+hi)/2)) (Real.pi*(hi-lo)) := by
  have hangle : 2*Real.pi*lo=2*Real.pi*((lo+hi)/2)-Real.pi*(hi-lo) := by ring
  apply Prod.ext
  · dsimp [boundaryPoint,arcMinus,vsub,vsmul,quarterTurn]
    rw [hangle,Real.cos_sub]
    ring
  · dsimp [boundaryPoint,arcMinus,vsub,vsmul,quarterTurn]
    rw [hangle,Real.sin_sub]
    ring

def wheelPoints {n : ℕ} {centers : Fin n → Point}
    (C : BoundaryCycle centers) (central : Fin n) : WheelPoints C.count where
  central := centers central
  inner := fun i => centralVertex C central (reverseIndex i)
  boundary := fun i => C.switch (reverseIndex i)
  ring := fun i => centers (C.owner (reverseIndex i))
  arcMid := fun i => arcMidpoint C (reverseIndex i)
  halfArc := fun i => C.halfArc (reverseIndex i)

private theorem cross_swap (u v : Point) : cross u v=-cross v u := by
  unfold cross
  ring

theorem wheelPoints_coordinateGeometry
    {n : ℕ} {centers : Fin n → Point} {σ R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R<1/2)
    (hc : covers n centers σ) (hσR : σ<R)
    (central : Fin n) (hlabels : ∀ j, j∈unitBoundaryCells centers ↔ j≠central)
    (hnoTriple : NoVoronoiTripleAwayFrom centers central) :
    CoordinateGeometry (wheelPoints C central) C.count_pos R := by
  refine {
    central_cross := ?_
    central_cones := ?_
    outer_rays := ?_
    halfArc_mem := ?_
    halfArc_sum := ?_
    shared_left := ?_
    shared_right := ?_
    arcMid_unit := ?_
    boundary_plus := ?_
    boundary_minus := ?_
    ring_normalized := ?_
    inner_strict := ?_
    inner_ring := ?_
    next_inner_ring := ?_
    boundary_ring := ?_
    next_boundary_ring := ?_ }
  · intro i
    change cross (vsub (centralVertex C central (reverseIndex i)) (centers central))
      (vsub (centralVertex C central (edgeIndex C i)) (centers central))≠0
    rw [← next_edgeIndex C i,cross_swap]
    exact neg_ne_zero.mpr (central_cross_ne C h hR central hlabels hnoTriple (edgeIndex C i))
  · intro i j hij w hi hj
    have heij : edgeIndex C i≠edgeIndex C j := fun heq => hij (edgeIndex_injective C heq)
    change PositiveCone
      (vsub (centralVertex C central (reverseIndex i)) (centers central))
      (vsub (centralVertex C central (edgeIndex C i)) (centers central)) w at hi
    change PositiveCone
      (vsub (centralVertex C central (reverseIndex j)) (centers central))
      (vsub (centralVertex C central (edgeIndex C j)) (centers central)) w at hj
    rw [← next_edgeIndex C i] at hi
    rw [← next_edgeIndex C j] at hj
    exact central_positiveCones_disjoint C h hR central hlabels hnoTriple
      (edgeIndex C i) (edgeIndex C j) heij w
      (positiveCone_symm.mp hi) (positiveCone_symm.mp hj)
  · intro i
    change FourRays
      (vsub (centralVertex C central (reverseIndex i)) (centers (C.owner (reverseIndex i))))
      (vsub (centralVertex C central (edgeIndex C i)) (centers (C.owner (reverseIndex i))))
      (vsub (C.switch (edgeIndex C i)) (centers (C.owner (reverseIndex i))))
      (vsub (C.switch (reverseIndex i)) (centers (C.owner (reverseIndex i))))
    rw [← next_edgeIndex C i]
    have hrays := actual_outer_four_rays_positive C h hR central hlabels hnoTriple (edgeIndex C i)
    dsimp only at hrays
    exact Or.inl ⟨hrays.2.2.2,hrays.1,hrays.2.1,hrays.2.2.1⟩
  · intro i
    change 0 ≤ C.halfArc (reverseIndex i) ∧ C.halfArc (reverseIndex i) ≤ Real.pi / 2
    exact ⟨(C.halfArc_pos (reverseIndex i)).le,
      by linarith [C.halfArc_lt_pi_div_six h hR (reverseIndex i),Real.pi_pos]⟩
  · change (∑ i, C.halfArc (reverseIndex i))=Real.pi
    have hsum := Equiv.sum_comp (Equiv.ofBijective (@reverseIndex C.count)
      reverseIndex_bijective) C.halfArc
    exact hsum.trans C.halfArc_sum
  · intro i
    change sqDist (centralVertex C central (reverseIndex i)) (centers central)=
      sqDist (centralVertex C central (reverseIndex i)) (centers (C.owner (reverseIndex i)))
    rw [← next_edgeIndex C i]
    exact (central_edge_equidistant C h hR central hlabels hnoTriple (edgeIndex C i)).2
  · intro i
    change sqDist (centralVertex C central (edgeIndex C i)) (centers central)=
      sqDist (centralVertex C central (edgeIndex C i)) (centers (C.owner (reverseIndex i)))
    rw [← next_edgeIndex C i]
    exact (central_edge_equidistant C h hR central hlabels hnoTriple (edgeIndex C i)).1
  · intro i
    exact boundaryPoint_sqNorm _
  · intro i
    exact arc_plus_midpoint _ _
  · intro i
    change C.switch (edgeIndex C i)=arcMinus (arcMidpoint C (reverseIndex i))
      (C.halfArc (reverseIndex i))
    rw [C.switch_eq_next_start (edgeIndex C i),next_edgeIndex C i]
    exact arc_minus_midpoint _ _
  · intro i
    exact (h.radial_wall _).le
  · intro i
    exact cell_distance_lt_of_smaller_cover hc hσR
      (centralVertex_cells C h hR central hlabels hnoTriple (reverseIndex i)).1
  · intro i
    exact cell_distance_le h.covering
      (centralVertex_cells C h hR central hlabels hnoTriple (reverseIndex i)).2.1
  · intro i
    change sqDist (centralVertex C central (edgeIndex C i))
      (centers (C.owner (reverseIndex i)))≤R^2
    rw [← next_edgeIndex C i]
    exact cell_distance_le h.covering
      (centralVertex_cells C h hR central hlabels hnoTriple (edgeIndex C i)).2.2
  · intro i
    exact cell_distance_le h.covering (C.switch_cells (reverseIndex i)).1
  · intro i
    change sqDist (C.switch (edgeIndex C i)) (centers (C.owner (reverseIndex i)))≤R^2
    rw [← next_edgeIndex C i]
    exact cell_distance_le h.covering (C.switch_cells (edgeIndex C i)).2

/-- All continuous point-data assumptions of the wheel area reduction are
extracted from the actual normalized wheel-class cover. -/
theorem normalized_wheel_coordinate_geometry
    {n : ℕ} {centers : Fin n → Point} {σ R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R<1/2)
    (hc : covers n centers σ) (hσR : σ<R)
    (central : Fin n) (hlabels : ∀ j, j∈unitBoundaryCells centers ↔ j≠central)
    (hnoTriple : NoVoronoiTripleAwayFrom centers central) :
    ∃ P : WheelPoints C.count, CoordinateGeometry P C.count_pos R :=
  ⟨wheelPoints C central,wheelPoints_coordinateGeometry C h hR hc hσR central hlabels hnoTriple⟩

theorem normalized_wheel_geometry
    {n : ℕ} {centers : Fin n → Point} {σ R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R<1/2)
    (hc : covers n centers σ) (hσR : σ<R)
    (central : Fin n) (hlabels : ∀ j, j∈unitBoundaryCells centers ↔ j≠central)
    (hnoTriple : NoVoronoiTripleAwayFrom centers central) :
    ∃ D : WheelData C.count, WheelGeometry D C.count_pos R := by
  obtain ⟨P,hP⟩ := normalized_wheel_coordinate_geometry C h hR hc hσR central hlabels hnoTriple
  exact ⟨P.withAngles C.count_pos,toWheelGeometry hP⟩

end
end DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialWheelTransport

module

public import DiskCovering.N10.Lower.Classification.ScalarGates
public import DiskCovering.N10.Lower.Geometry.RadialPhysicalIntersections

@[expose] public section

/-!
genuine ten-disk lower-bound preparation.

The fixed target normalization retains sigma<radius. Actual boundary arcs
force eight or nine distinct owners. In the eight-owner branch the explicit
physical radius-r intersections are covered by the two actual complementary
labels. These data are derived from an arbitrary smaller cover; no supplied
pair-circle genericity, residual assignment, or boundary count is assumed.
The pair-arc lower bound and subsequent five-cycle separation remain a
separate geometric transport.
-/

namespace DiskCovering.N10.Lower.Classification
open Root (radius radius_coarse_bounds)
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialArcCapacity
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialCycleNeighbors
open DiskCovering.N10.Lower.Geometry.UnitDiskVoronoi.RadialPhysicalIntersections

noncomputable section

theorem strict_cover_normalized_boundary_class
    {centers : Fin 10 → Point} {r : ℝ}
    (hc : covers 10 centers r) (hr : r < radius) :
    ∃ (σ : ℝ) (moved : Fin 10 → Point) (C : BoundaryCycle moved),
      r < σ ∧ σ < radius ∧ covers 10 moved σ ∧ NormalizedCover moved radius ∧
      (C.count=8 ∨ C.count=9) := by
  obtain ⟨σ,moved,hrσ,hσR,hcover,hnorm⟩ :=
    strict_cover_has_fixed_radial_general_position hc hr
      (by linarith [radius_coarse_bounds.2])
  obtain ⟨C⟩ := boundaryCycle_exists hnorm radius_coarse_bounds.2
  have hbudget : (7 : ℝ)*Real.arcsin radius < Real.pi := by
    have hg := ScalarGates.seven_outer_impossible
    dsimp [ScalarGates.a] at hg
    linarith
  have hlo := boundary_count_gt C hnorm radius_coarse_bounds.2 7 hbudget
  have hhi := boundary_count_lt_center_count C hnorm radius_coarse_bounds.2
  exact ⟨σ,moved,C,hrσ,hσR,hcover,hnorm,by omega⟩

theorem eight_boundary_inner_intersections_covered_by_two
    {centers : Fin 10 → Point} {σ : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers radius)
    (hc : covers 10 centers σ) (hσ : σ < radius) (hcount : C.count=8) :
    ∃ left right : Fin 10, left ≠ right ∧
      (∀ j, j ∉ unitBoundaryCells centers ↔ j=left ∨ j=right) ∧
      ∀ i : Fin C.count,
        sqNorm (C.innerIntersection radius i) < 1 ∧
        sqDist (C.innerIntersection radius i) (centers (C.owner i)) = radius^2 ∧
        sqDist (C.innerIntersection radius i) (centers (C.owner (C.next i))) = radius^2 ∧
        (sqDist (C.innerIntersection radius i) (centers left) ≤ σ^2 ∨
          sqDist (C.innerIntersection radius i) (centers right) ≤ σ^2) := by
  have hbudget : ((C.count : ℝ)-3)*Real.arcsin radius +
      Real.arcsin (2*radius) < Real.pi := by
    have hg := ScalarGates.eight_outer_no_triple
    dsimp [ScalarGates.a,ScalarGates.b] at hg
    rw [hcount]
    norm_num
    linarith
  obtain ⟨left,right,hne,hlabels,hcover⟩ :=
    C.innerIntersections_covered_by_two h radius_coarse_bounds.2 hc hσ
      (by omega : 10=C.count+2) hbudget
  refine ⟨left,right,hne,hlabels,?_⟩
  intro i
  have hp := C.innerIntersection_properties h hc hσ i
  exact ⟨hp.1,hp.2.1,hp.2.2,hcover i⟩

theorem nine_boundary_unique_interior
    {centers : Fin 10 → Point}
    (C : BoundaryCycle centers) (h : NormalizedCover centers radius)
    (hcount : C.count=9) :
    ∃ central : Fin 10, ∀ i, i ∈ unitBoundaryCells centers ↔ i≠central :=
  exists_unique_interior_label (by norm_num : 2≤10) C h radius_coarse_bounds.2 hcount

end
end DiskCovering.N10.Lower.Classification

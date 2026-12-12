module

public import DiskCovering.N6.Lower.Classification.Boundary.BoundaryCount
public import DiskCovering.Geometry.Radial.RadialBoundaryCycle

@[expose] public section

/-! Six-disk actual boundary cycle at the retained radius. The existing
finite partition and seam construction are adapted to the verified 4/21
turn cap; no radius < 1/2 premise or invented owner record is used. -/

namespace DiskCovering.N6.Lower.Classification.Boundary
open Root (radius)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryArc
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryRegularity
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryPartition
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open scoped BigOperators

noncomputable section

/-- The genuine six-owner boundary cycle at the same normalized centers. -/
theorem normalized_boundary_cycle_exists {centers : Fin 6 → Point}
    (h : NormalizedCover centers radius) : Nonempty (BoundaryCycle centers) := by
  classical
  obtain ⟨P⟩ := boundaryPartition_exists_of_sin_bound h (η := 4/21)
    (by norm_num) (by norm_num) radius_lt_sin_four_pi_div_twentyone
  have hboundary : (unitBoundaryCells centers).card = 6 := by
    rw [all_cells_meet_boundary h]
    simp
  have howners := Fintype.card_le_of_injective P.boundarySector P.boundarySector_injective
  have hcutbound : (unitBoundaryCells centers).card ≤ P.cuts.length - 1 := by
    simpa [BoundaryOwner] using howners
  have hlen : 3 ≤ P.cuts.length := by omega
  exact boundaryCycle_of_partition h P hlen

end
end DiskCovering.N6.Lower.Classification.Boundary

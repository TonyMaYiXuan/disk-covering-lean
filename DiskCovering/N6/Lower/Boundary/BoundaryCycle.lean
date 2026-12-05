module

public import DiskCovering.N6.Lower.Boundary.BoundaryCount
public import DiskCovering.Geometry.Radial.RadialBoundaryCycle

@[expose] public section

/-! Six-disk actual boundary cycle at the retained radius. The existing
finite partition and seam construction are adapted to the verified 4/21
turn cap; no radius < 1/2 premise or invented owner record is used. -/

namespace DiskCovering.N6

open DiskCovering.RadialNormalization
open DiskCovering.UnitDiskVoronoi
open DiskCovering.UnitDiskVoronoi.RadialBoundaryArc
open DiskCovering.UnitDiskVoronoi.RadialBoundaryRegularity
open DiskCovering.UnitDiskVoronoi.RadialBoundaryVertices
open DiskCovering.UnitDiskVoronoi.RadialBoundaryPartition
open DiskCovering.UnitDiskVoronoi.RadialBoundaryCycle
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
end DiskCovering.N6

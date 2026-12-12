module

public import DiskCovering.N23.Lower.Classification.BoundaryBounds
public import DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle

@[expose] public section

namespace DiskCovering.N23.Lower.Classification
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.Basic (PreparedCover length length_vsub_swap length_vsub_triangle vsub)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi

namespace StrictVoronoiCover

variable (D : StrictVoronoiCover)

/-- Minimum degree uses the actual private points produced by preparation.
No lower bound for 22 disks is assumed in this proof. -/
theorem interior_degree_four (i : Fin D.m) (hi : i ∈ D.interiorSites) :
    4 ≤ (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center i).card := by
  have hi' : i ∉ unitBoundaryCells D.center := by
    simpa [Geometry.Radial.RadialStrictVoronoiCover.interiorSites,
      Geometry.Radial.RadialStrictVoronoiCover.boundaryOwners, Geometry.Basic.PreparedCover.boundaryOwners] using hi
  exact Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four
    D.normalizedCover D.prepared.private_points i hi'

/-- A true three-cycle is a face of this same diagram, rather than a
separating triangle that may be removed by a combinatorial filter. -/
theorem three_cycle_is_face {a b c : Fin D.m}
    (hab : VoronoiAdjacent D.center a b)
    (hbc : VoronoiAdjacent D.center b c)
    (hca : VoronoiAdjacent D.center c a) :
    ∃ f : D.Face, f.val = {a, b, c} :=
  Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face
    D.normalizedCover D.prepared.private_points hab hbc hca

theorem face_edge_length (f : D.Face) {i j : Fin D.m}
    (hi : i ∈ f.val) (hj : j ∈ f.val) :
    length (vsub (D.center i) (D.center j)) ≤ 2 * D.rho := by
  have htri := length_vsub_triangle (D.center i) (D.witness f) (D.center j)
  have hi' := D.witness_rod_length f hi
  have hj' := D.witness_rod_length f hj
  rw [length_vsub_swap (D.center i) (D.witness f)] at htri
  linarith

end StrictVoronoiCover
end DiskCovering.N23.Lower.Classification

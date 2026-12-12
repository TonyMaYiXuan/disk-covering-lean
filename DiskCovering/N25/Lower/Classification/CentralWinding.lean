module

public import DiskCovering.N25.Lower.Classification.CentralBoundary
public import DiskCovering.N25.Lower.Classification.ZeroWinding
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding

@[expose] public section

/-!
The actual central simple boundary winds once about the origin.

All original faces outside the central block have zero signed turn.
Their computed free boundary is the disjoint union of the positive outer
owner cycle and the reversed central rim.  The outer cycle has turn one,
so cancellation gives turn one on the actual central rim.  Deep sites
are never assigned a polar angle in this argument.
-/

namespace DiskCovering.N25.Lower.Classification
open Root (radius_lt_quarter)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.Radial.BoundaryFaceOrientation
open scoped BigOperators
noncomputable section

theorem Prepared25.central_exterior_face_partition {ρ : ℝ} (C : Prepared25 ρ) :
    faces C.center C.centralBlock ∪ C.exteriorFaces=
      (Finset.univ : Finset (VoronoiFace C.center)) :=
  DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding.face_partition C.centralBlock

theorem Prepared25.central_exterior_edges_disjoint {ρ : ℝ} (C : Prepared25 ρ) :
    Disjoint
      (allEdges (faces C.center C.centralBlock) (fun f=>directedEdges (positiveTriangle f)))
      (allEdges C.exteriorFaces (fun f=>directedEdges (positiveTriangle f))) :=
  DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding.edges_disjoint C.normalizedCover C.centralBlock

theorem Prepared25.central_rim_reverse_exterior {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) {e : Fin C.m×Fin C.m}
    (he : e∈rim C.center C.centralBlock) :
    e.swap∈allEdges C.exteriorFaces (fun f=>directedEdges (positiveTriangle f)) :=
  DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding.rim_reverse_exterior C.centralCutData.interior D he

theorem Prepared25.exterior_boundary_partition {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) :
    boundaryEdges C.exteriorFaces (fun f=>directedEdges (positiveTriangle f))=
      outerEdges C.boundary ∪ (rim C.center C.centralBlock).image Prod.swap ∧
    Disjoint (outerEdges C.boundary) ((rim C.center C.centralBlock).image Prod.swap) :=
  DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding.exterior_boundary_partition C.normalizedCover
    (C.radius_lt.trans (radius_lt_quarter.trans (by norm_num))) C.boundary C.centralCutData.interior D

theorem Prepared25.central_boundary_turn_one {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) :
    (∑ i : Fin D.size,DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (D.vertex i))
      (C.center (D.vertex (finRotate D.size i))))=1 :=
  DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding.central_boundary_turn_one C.normalizedCover
    (C.radius_lt.trans (radius_lt_quarter.trans (by norm_num))) C.boundary C.centralCutData.interior D (C.exterior_vertex_outside)

theorem Prepared25.centralBoundary_turn_one {ρ : ℝ} (C : Prepared25 ρ) :
    (∑ i : Fin C.centralBoundary.size,
      DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (C.centralBoundary.vertex i))
        (C.center (C.centralBoundary.vertex (finRotate C.centralBoundary.size i))))=1 :=
  C.central_boundary_turn_one C.centralBoundary


end
end DiskCovering.N25.Lower.Classification

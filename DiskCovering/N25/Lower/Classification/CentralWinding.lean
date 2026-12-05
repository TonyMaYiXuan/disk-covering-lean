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

namespace DiskCovering.N25.Classification

open UnitDiskVoronoi VoronoiFaceOrientation CentralPatchBoundary
open FiniteBoundaryIntegral BoundaryFaceOrientation
open scoped BigOperators
noncomputable section

theorem Prepared25.central_exterior_face_partition {ρ : ℝ} (C : Prepared25 ρ) :
    faces C.center C.centralBlock ∪ C.exteriorFaces=
      (Finset.univ : Finset (VoronoiFace C.center)) :=
  VoronoiPatchWinding.face_partition C.centralBlock

theorem Prepared25.central_exterior_edges_disjoint {ρ : ℝ} (C : Prepared25 ρ) :
    Disjoint
      (allEdges (faces C.center C.centralBlock) (fun f=>directedEdges (positiveTriangle f)))
      (allEdges C.exteriorFaces (fun f=>directedEdges (positiveTriangle f))) :=
  VoronoiPatchWinding.edges_disjoint C.normalizedCover C.centralBlock

theorem Prepared25.central_rim_reverse_exterior {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) {e : Fin C.m×Fin C.m}
    (he : e∈rim C.center C.centralBlock) :
    e.swap∈allEdges C.exteriorFaces (fun f=>directedEdges (positiveTriangle f)) :=
  VoronoiPatchWinding.rim_reverse_exterior C.centralCutData.interior D he

theorem Prepared25.exterior_boundary_partition {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) :
    boundaryEdges C.exteriorFaces (fun f=>directedEdges (positiveTriangle f))=
      outerEdges C.boundary ∪ (rim C.center C.centralBlock).image Prod.swap ∧
    Disjoint (outerEdges C.boundary) ((rim C.center C.centralBlock).image Prod.swap) :=
  VoronoiPatchWinding.exterior_boundary_partition C.normalizedCover
    (C.radius_lt.trans (radius_lt_quarter.trans (by norm_num))) C.boundary C.centralCutData.interior D

theorem Prepared25.central_boundary_turn_one {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) :
    (∑ i : Fin D.size,SignedAngle.turn (C.center (D.vertex i))
      (C.center (D.vertex (finRotate D.size i))))=1 :=
  VoronoiPatchWinding.central_boundary_turn_one C.normalizedCover
    (C.radius_lt.trans (radius_lt_quarter.trans (by norm_num))) C.boundary C.centralCutData.interior D (C.exterior_vertex_outside)

theorem Prepared25.centralBoundary_turn_one {ρ : ℝ} (C : Prepared25 ρ) :
    (∑ i : Fin C.centralBoundary.size,
      SignedAngle.turn (C.center (C.centralBoundary.vertex i))
        (C.center (C.centralBoundary.vertex (finRotate C.centralBoundary.size i))))=1 :=
  C.central_boundary_turn_one C.centralBoundary


end
end DiskCovering.N25.Classification

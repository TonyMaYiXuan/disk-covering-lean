module

public import DiskCovering.Geometry.UnitDiskVoronoi.FiniteComplex
public import DiskCovering.N22.Lower.Classification.RealVoronoi
public import DiskCovering.N22.Lower.Classification.ActualFreeEdge

@[expose] public section

/-! The finite skeleton and triangles keep the actual Voronoi labels.
The Euler count is the proved count of these same restricted cells.
-/

namespace DiskCovering.N22.Lower.Classification

open Geometry.FiniteComplex.FiniteLinkEuler Geometry.UnitDiskVoronoi
noncomputable section

export Geometry.UnitDiskVoronoi (actualLinkSkeleton sym2SiteSet_injective actualLink_faces_free actualLink_unique_face_of_two_edges actualLink_skeleton_edge_card actualLink_face_card)

namespace ActualFace
export Geometry.UnitDiskVoronoi.VoronoiFace (linkTriangle linkTriangle_vertices linkTriangle_valid linkTriangle_edge local_edge_card)
end ActualFace

namespace StrictVoronoiCover

variable (D : StrictVoronoiCover)

theorem actualLink_euler :
    Fintype.card (Fin D.m)+Fintype.card D.Face =
      Nat.card (actualLinkSkeleton D.center).edgeSet+1 := by
  have h := D.actual_euler
  rw [actualLink_skeleton_edge_card, actualLink_face_card]
  simp only [Fintype.card_fin]
  change (D.m : ℤ)-((voronoiEdges D.center).card : ℤ)+
    ((voronoiFaces D.base.center).card : ℤ)=1 at h
  omega

end StrictVoronoiCover
end
end DiskCovering.N22.Lower.Classification

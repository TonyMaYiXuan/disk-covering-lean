module

public import DiskCovering.N21.Lower.Classification.RealVoronoi
public import DiskCovering.Geometry.UnitDiskVoronoi.FaceSides
public import DiskCovering.Geometry.UnitDiskVoronoi.OrientedFaces
public import DiskCovering.Geometry.UnitDiskVoronoi.DirectedBoundary
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

/-! The N21 chain uses the shared actual clipped Voronoi faces, their
opposite-side geometry, and their oriented integer boundary. -/

namespace DiskCovering.N21.Lower.Classification

abbrev ActualFace {m : ℕ} (centers : Fin m → Point) :=
  Geometry.UnitDiskVoronoi.VoronoiFace centers

export Geometry.UnitDiskVoronoi (voronoi_owner_of_equal_distance voronoi_strictly_farther_of_not_owner voronoi_shared_pair_opposite_of_exclusive_owners positive_actual_edge_unique actual_faces_have_free_edge actualDirectedEdges actualDirectedBoundary actualDirectedBoundary_simple actualDirectedBoundary_balanced actualDirectedBoundary_sum)

namespace ActualFace
export Geometry.UnitDiskVoronoi.VoronoiFace (shared_pair_opposite eq_three_members distinct_shared_pair_opposite originalOrientation positiveSecond positiveThird positiveEdges positive_labels positive_orientation positive_edges_area positive_edge_side positive_edge_iff_pair)
end ActualFace

end DiskCovering.N21.Lower.Classification

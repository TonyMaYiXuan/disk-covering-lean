module

public import DiskCovering.N22.Lower.Classification.OrientedFaces

@[expose] public section

/-! Preserve the 22-disk names for the shared real-face free-edge results. -/

namespace DiskCovering.N22.Lower.Classification

export Geometry.UnitDiskVoronoi (positive_actual_edge_unique actual_faces_have_free_edge)

namespace ActualFace
export Geometry.UnitDiskVoronoi.VoronoiFace (positive_edge_side positive_edge_iff_pair)
end ActualFace

end DiskCovering.N22.Lower.Classification

module

public import DiskCovering.N22.Lower.Classification.FaceSides
public import DiskCovering.Geometry.UnitDiskVoronoi.OrientedFaces

@[expose] public section

/-! The 22-disk face orientation uses the shared actual Voronoi face. -/

namespace DiskCovering.N22.Lower.Classification.ActualFace

export Geometry.UnitDiskVoronoi.VoronoiFace (originalOrientation positiveSecond positiveThird positiveEdges positive_labels positive_orientation positive_edges_area)

end DiskCovering.N22.Lower.Classification.ActualFace

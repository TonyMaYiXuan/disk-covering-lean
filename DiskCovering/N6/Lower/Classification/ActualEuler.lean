module

public import DiskCovering.Geometry.UnitDiskVoronoi.Euler

@[expose] public section

/-! Case-local names for the common Euler relation of actual Voronoi cells. -/

namespace DiskCovering.N6.Lower.Classification

noncomputable abbrev restrictedVoronoiCellSet := @Geometry.UnitDiskVoronoi.restrictedVoronoiCellSet
noncomputable abbrev voronoiEdges := @Geometry.UnitDiskVoronoi.voronoiEdges
noncomputable abbrev mem_voronoiEdges_iff := @Geometry.UnitDiskVoronoi.mem_voronoiEdges_iff
noncomputable abbrev pair_mem_voronoiEdges_iff := @Geometry.UnitDiskVoronoi.pair_mem_voronoiEdges_iff
noncomputable abbrev voronoi_dual_euler := @Geometry.UnitDiskVoronoi.voronoi_dual_euler

end DiskCovering.N6.Lower.Classification

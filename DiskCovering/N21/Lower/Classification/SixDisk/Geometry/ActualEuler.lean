module

public import DiskCovering.Geometry.UnitDiskVoronoi.Euler

@[expose] public section

/-! Case-local names for the common Euler relation of actual Voronoi cells. -/

namespace DiskCovering.N21.Lower.Classification.SixDisk.Geometry

noncomputable abbrev restrictedVoronoiCellSet := @DiskCovering.Geometry.UnitDiskVoronoi.restrictedVoronoiCellSet
noncomputable abbrev voronoiEdges := @DiskCovering.Geometry.UnitDiskVoronoi.voronoiEdges
noncomputable abbrev mem_voronoiEdges_iff := @DiskCovering.Geometry.UnitDiskVoronoi.mem_voronoiEdges_iff
noncomputable abbrev pair_mem_voronoiEdges_iff := @DiskCovering.Geometry.UnitDiskVoronoi.pair_mem_voronoiEdges_iff
noncomputable abbrev voronoi_dual_euler := @DiskCovering.Geometry.UnitDiskVoronoi.voronoi_dual_euler

end DiskCovering.N21.Lower.Classification.SixDisk.Geometry

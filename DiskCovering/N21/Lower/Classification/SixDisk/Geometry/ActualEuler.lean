module

public import DiskCovering.Geometry.UnitDiskVoronoi.Euler

@[expose] public section

/-! Case-local names for the common Euler relation of actual Voronoi cells. -/

namespace DiskCovering.N21.SixDisk.Geometry

noncomputable abbrev restrictedVoronoiCellSet := @DiskCovering.UnitDiskVoronoi.restrictedVoronoiCellSet
noncomputable abbrev voronoiEdges := @DiskCovering.UnitDiskVoronoi.voronoiEdges
noncomputable abbrev mem_voronoiEdges_iff := @DiskCovering.UnitDiskVoronoi.mem_voronoiEdges_iff
noncomputable abbrev pair_mem_voronoiEdges_iff := @DiskCovering.UnitDiskVoronoi.pair_mem_voronoiEdges_iff
noncomputable abbrev voronoi_dual_euler := @DiskCovering.UnitDiskVoronoi.voronoi_dual_euler

end DiskCovering.N21.SixDisk.Geometry

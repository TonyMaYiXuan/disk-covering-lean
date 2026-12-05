module

public import DiskCovering.N16.Lower.Classification.Graph
public import DiskCovering.Geometry.UnitDiskVoronoi.Euler

@[expose] public section

/-! Sixteen-disk names for the common Euler relation of actual Voronoi cells. -/

namespace DiskCovering.N16.Classification

open DiskCovering.N16.Root

noncomputable abbrev restrictedVoronoiCellSet := @DiskCovering.UnitDiskVoronoi.restrictedVoronoiCellSet
noncomputable abbrev voronoiEdges := @DiskCovering.UnitDiskVoronoi.voronoiEdges
noncomputable abbrev mem_voronoiEdges_iff := @DiskCovering.UnitDiskVoronoi.mem_voronoiEdges_iff
noncomputable abbrev pair_mem_voronoiEdges_iff := @DiskCovering.UnitDiskVoronoi.pair_mem_voronoiEdges_iff
noncomputable abbrev voronoi_dual_euler := @DiskCovering.UnitDiskVoronoi.voronoi_dual_euler

end DiskCovering.N16.Classification

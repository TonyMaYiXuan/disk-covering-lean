module

public import DiskCovering.N22.Lower.Classification.RealVoronoi
public import DiskCovering.Geometry.UnitDiskVoronoi.FaceSides

@[expose] public section

/-! The 22-disk construction uses the same actual Voronoi face type and
opposite-side theorems as the shared finite-center geometry. -/

namespace DiskCovering.N22.Classification

abbrev ActualFace {m : ℕ} (centers : Fin m → Point) :=
  UnitDiskVoronoi.VoronoiFace centers

export UnitDiskVoronoi (voronoi_owner_of_equal_distance
  voronoi_strictly_farther_of_not_owner
  voronoi_shared_pair_opposite_of_exclusive_owners)

namespace ActualFace
export UnitDiskVoronoi.VoronoiFace (shared_pair_opposite eq_three_members
  distinct_shared_pair_opposite)
end ActualFace

end DiskCovering.N22.Classification

module

public import DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiBoundary
public import DiskCovering.N22.Lower.Classification.ActualDirectedBoundary

@[expose] public section

/-!
The boundary of the actual all-interior face family.

Each surviving directed edge has an actual III face on the left and an
actual IIO face on the right.  The outside label is an index of the *same*
physical owner cycle extracted from the original strict cover.  This local
transport does not assume a triangulated disk or a prescribed face list.

The last theorem extracts a simple positive-area supported cycle when the
actual III family is nonempty.  It does not assert that this cycle encloses
the origin: that additional location theorem is a separate obligation.
-/

namespace DiskCovering.N22.Lower.Classification
open Root (radius)
open Geometry.Radial (RadialStrictVoronoiCover)

open Geometry.UnitDiskVoronoi Geometry.Rod.FiniteDirectedCycles Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators
noncomputable section

export Geometry.Rod.FiniteDirectedCycles (exists_positive_weight_cycle)

namespace StrictVoronoiCover

abbrev ActualSupportedCycle (D : StrictVoronoiCover) :=
  @Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualSupportedCycle 22 radius D

namespace ActualSupportedCycle

end ActualSupportedCycle

end StrictVoronoiCover
end
end DiskCovering.N22.Lower.Classification

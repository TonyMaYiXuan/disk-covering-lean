module

public import DiskCovering.Geometry.Radial.RadialCycleNeighbors
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

/-! The switches and elementary cyclic indexing of the actual boundary
partition.  These declarations are derived from `BoundaryCycle` itself;
no combinatorial model or additional boundary incidence is assumed. -/

namespace DiskCovering.N24.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle (next)
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle (BoundaryCycle)

open DiskCovering.Geometry.Radial.RadialNormalization
open scoped BigOperators

noncomputable section
variable {n : ℕ} {centers : Fin n → Point} (C : BoundaryCycle centers)

theorem next_eq_finRotate (i : Fin C.count) : C.next i = finRotate C.count i := by
  apply Fin.ext
  exact (DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i).symm

end
end DiskCovering.N24.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle

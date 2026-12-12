module

public import DiskCovering.Geometry.Radial.RadialCycleNeighbors
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

/-! The boundary-cycle successor agrees with the finite rotation used by the N15 census. -/

namespace DiskCovering.N15.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle (next)
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle (BoundaryCycle)

variable {n : ℕ} {centers : Fin n → Point} (C : BoundaryCycle centers)

@[expose] public section

theorem next_eq_finRotate (i : Fin C.count) : C.next i = finRotate C.count i := by
  apply Fin.ext
  exact (DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i).symm
end
end DiskCovering.N15.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle

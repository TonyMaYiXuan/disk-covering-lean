module

public import DiskCovering.Geometry.Radial.RadialCycleNeighbors
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

/-! The boundary-cycle successor agrees with the finite rotation used by the N15 census. -/

namespace DiskCovering.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle

variable {n : ℕ} {centers : Fin n → Point} (C : BoundaryCycle centers)

@[expose] public section

theorem next_eq_finRotate (i : Fin C.count) : C.next i = finRotate C.count i := by
  apply Fin.ext
  exact (DiskCovering.FiniteDirectedCycles.finRotate_val i).symm
end
end DiskCovering.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle

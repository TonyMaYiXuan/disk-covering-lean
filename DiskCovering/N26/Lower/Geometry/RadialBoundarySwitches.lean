module

public import DiskCovering.Geometry.Radial.RadialCycleNeighbors
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

namespace DiskCovering.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle

variable {n : ℕ} {centers : Fin n → Point} (C : BoundaryCycle centers)

public theorem next_eq_finRotate (i : Fin C.count) : C.next i = finRotate C.count i := by
  apply Fin.ext
  exact (DiskCovering.FiniteDirectedCycles.finRotate_val i).symm

end DiskCovering.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle

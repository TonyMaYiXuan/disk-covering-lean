module

public import DiskCovering.Geometry.Radial.RadialCycleNeighbors
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

namespace DiskCovering.N28.Lower.Classification

open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle

/-- The radial boundary successor in the finite cyclic indexing. -/
public theorem boundary_next_eq_finRotate {n : ℕ} {d : Fin n → Point}
    (C : BoundaryCycle d) (i : Fin C.count) : C.next i = finRotate C.count i := by
  apply Fin.ext
  exact (Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i).symm

end DiskCovering.N28.Lower.Classification

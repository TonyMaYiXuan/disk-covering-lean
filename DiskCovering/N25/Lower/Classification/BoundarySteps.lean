module

public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
public import DiskCovering.Geometry.Radial.RadialCycleNeighbors
public import DiskCovering.N25.Lower.Classification.Preparation

@[expose] public section

namespace DiskCovering.N25.Lower.Classification.Prepared25

open Geometry.UnitDiskVoronoi

theorem boundary_next_eq_rotate {ρ : ℝ} (C : Prepared25 ρ) (i : Fin C.boundary.count) :
    C.boundary.next i = finRotate C.boundary.count i := by
  apply Fin.ext
  exact (Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i).symm

/-- Consecutive owners share the switch of the original responsibility cycle. -/
theorem boundary_step_adjacent {ρ : ℝ} (C : Prepared25 ρ) (i : Fin C.boundary.count) :
    VoronoiAdjacent C.center (C.boundary.owner i) (C.boundary.owner (C.boundary.next i)) :=
  ⟨C.boundary.neighbor_labels_ne ((by decide : 2 ≤ 14).trans C.boundary_lower) i,
    C.boundary.switch i, (C.boundary.switch_cells i).1, (C.boundary.switch_cells i).2⟩

end DiskCovering.N25.Lower.Classification.Prepared25

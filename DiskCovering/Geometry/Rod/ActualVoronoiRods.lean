module

public import DiskCovering.Geometry.Radial.RadialCycleNeighbors
public import DiskCovering.Geometry.UnitDiskVoronoi.Faces

@[expose] public section

namespace DiskCovering.UnitDiskVoronoi

namespace RadialBoundaryCycle.BoundaryCycle

variable {n : ℕ} {centers : Fin n → Point} {r : ℝ}

/-- One actual switch supplies both incident owner rods, including at the seam. -/
theorem switch_rods (C : BoundaryCycle centers) (hc : covers n centers r) (i : Fin C.count) :
    sqDist (C.switch i) (centers (C.owner i)) ≤ r ^ 2 ∧
      sqDist (C.switch i) (centers (C.owner (C.next i))) ≤ r ^ 2 :=
  ⟨cell_distance_le hc (C.switch_cells i).1, cell_distance_le hc (C.switch_cells i).2⟩

end RadialBoundaryCycle.BoundaryCycle

namespace VoronoiFace

variable {n : ℕ} {centers : Fin n → Point} {r : ℝ}

/-- Each incident site is within the covering radius of the same canonical witness. -/
theorem witness_rod (f : VoronoiFace centers) (hc : covers n centers r)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    {i : Fin n} (hi : i ∈ f.val) :
    sqDist f.witness (centers i) ≤ r ^ 2 :=
  cell_distance_le hc (f.witness_mem hnoThree i hi)

end VoronoiFace
end DiskCovering.UnitDiskVoronoi

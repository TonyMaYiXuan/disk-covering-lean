module

public import DiskCovering.N18.Lower.Classification.CensusAngles
public import DiskCovering.N18.Lower.Classification.Transport
public import DiskCovering.Geometry.UnitDiskVoronoi.Circle

@[expose] public section

namespace DiskCovering.N18.Lower.Classification.Census

/-- The classified rod network and its necessary angle domain use the same
actual anchors. Each face contributes one position shared by all its rods. -/
structure ModelRealization (m : NormalForm) (r : ℝ) where
  point : Nat → Point
  theta : Fin m.kernel.branch.B → ℝ
  anchors : ∀ i : Fin m.kernel.branch.B, point i.val = Geometry.UnitDiskVoronoi.boundaryPoint (theta i)
  rods : RodsSatisfied m.kernel.branch.B (modelFaces m) point r
  radius_nonneg : 0 ≤ r
  angles : AngleRealization m
  angles_eq : ∀ i, angles.x i = 100000 * theta i

end DiskCovering.N18.Lower.Classification.Census

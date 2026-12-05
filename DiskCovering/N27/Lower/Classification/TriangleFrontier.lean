module

public import DiskCovering.N27.Lower.Classification.OrientedBoundary
public import DiskCovering.N27.Lower.Geometry.VoronoiFaceFrontier

@[expose] public section

/-! The original block faces carry the same orientation and closed triangles
as the common Voronoi frontier theorem. -/

namespace DiskCovering.N27.Classification.ActualFaceGeometry

open UnitDiskVoronoi VoronoiFaceOrientation RadialNormalization
open scoped Classical
noncomputable section

def Face.closedTriangle {m : ℕ} {centers : Fin m → Point} (f : Face centers) : Set Point :=
  PlaneTriangleTopology.triangle (centers (f.labels 0))
    (centers f.positiveSecond) (centers f.positiveThird)

def triangleUnion {m : ℕ} {centers : Fin m → Point}
    (faces : Finset (Face centers)) : Set Point :=
  {p | ∃ f ∈ faces, p ∈ f.closedTriangle}

private theorem positiveEdges_eq {m : ℕ} {centers : Fin m → Point} (f : Face centers) :
    f.positiveEdges = directedEdges (positiveTriangle f) := by
  have ho : f.originalOrientation = orient (centers (f.labels 0))
      (centers (f.labels 1)) (centers (f.labels 2)) := rfl
  unfold Face.positiveEdges Face.positiveSecond Face.positiveThird
    positiveTriangle directedEdges
  rw [ho]
  split_ifs <;> rfl

private theorem closedTriangle_eq {m : ℕ} {centers : Fin m → Point} (f : Face centers) :
    f.closedTriangle = VoronoiFaceFrontier.VoronoiFace.closedTriangle f := by
  have ho : f.originalOrientation = orient (centers (f.labels 0))
      (centers (f.labels 1)) (centers (f.labels 2)) := rfl
  unfold Face.closedTriangle Face.positiveSecond Face.positiveThird
    VoronoiFaceFrontier.VoronoiFace.closedTriangle positiveTriangle
  rw [ho]
  split_ifs <;> rfl

theorem triangleUnion_eq_common {m : ℕ} {centers : Fin m → Point}
    (faces : Finset (Face centers)) :
    triangleUnion faces = VoronoiFaceFrontier.triangleUnion faces := by
  simp only [triangleUnion, VoronoiFaceFrontier.triangleUnion, closedTriangle_eq]

theorem actualDirectedBoundary_eq_common {m : ℕ} {centers : Fin m → Point}
    (faces : Finset (Face centers)) :
    actualDirectedBoundary faces =
      FiniteBoundaryIntegral.boundaryEdges faces (fun f => directedEdges (positiveTriangle f)) := by
  ext e
  simp only [actualDirectedBoundary, actualDirectedEdges, FiniteBoundaryIntegral.boundaryEdges,
    FiniteBoundaryIntegral.allEdges, Finset.mem_filter, Finset.mem_biUnion, positiveEdges_eq]

theorem triangleUnion_isCompact {m : ℕ} {centers : Fin m → Point} {r : ℝ}
    (h : NormalizedCover centers r) (hunit : ∀ i, inUnitDisk (centers i))
    (faces : Finset (Face centers)) : IsCompact (triangleUnion faces) := by
  rw [triangleUnion_eq_common]
  exact VoronoiFaceFrontier.triangleUnion_isCompact h hunit faces

theorem triangleUnion_frontier_subset_trace {m : ℕ} {centers : Fin m → Point} {r : ℝ}
    (h : NormalizedCover centers r) (hunit : ∀ i, inUnitDisk (centers i))
    (faces : Finset (Face centers)) :
    frontier (triangleUnion faces) ⊆
      VoronoiFaceFrontier.edgeTrace centers (actualDirectedBoundary faces) := by
  rw [triangleUnion_eq_common, actualDirectedBoundary_eq_common]
  exact VoronoiFaceFrontier.triangleUnion_frontier_subset_trace h hunit faces

end
end DiskCovering.N27.Classification.ActualFaceGeometry

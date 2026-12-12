module

public import DiskCovering.Geometry.UnitDiskVoronoi.BoundaryCycleIncidence

@[expose] public section

/-!
# A genuine normalized diagram with its constructed boundary cycle

This is a common continuous object, not a certificate of triangulation.
Its only ingredients are a normalized actual cover, a radius below 1/2,
and an actual boundary cycle.  Face incidence and Euler data are derived.
-/

namespace DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Basic (BoundaryCircumcenter FourPointCocircular PerturbationCurve sqNorm unitDisk_iff)

open Radial.RadialNormalization
open DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle Radial.UnitDiskVoronoi.RadialBoundaryCycle

noncomputable section

structure RadialDiagram {m : ℕ} (centers : Fin m → Point) (r : ℝ) where
  normalized : NormalizedCover centers r
  radius_lt_half : r < 1/2
  cycle : BoundaryCycle centers

namespace RadialDiagram
open DiskCovering.Geometry.Basic (BoundaryCircumcenter FourPointCocircular PerturbationCurve sqNorm unitDisk_iff)

variable {m : ℕ} {r : ℝ} {centers : Fin m → Point}
  (model : RadialDiagram centers r)

include model

theorem count_positive : 0 < m := by
  by_contra hnot
  have hm : m = 0 := by omega
  subst m
  exact Fin.elim0 (model.cycle.owner ⟨0, model.cycle.count_pos⟩)

theorem centers_injective : Function.Injective centers := model.normalized.distinct

theorem centers_in_disk : ∀ i, inUnitDisk (centers i) := by
  intro i
  apply (unitDisk_iff _).2
  nlinarith [model.normalized.radial_wall i, sq_nonneg r]

theorem boundary_count_lower : 7 ≤ model.cycle.count :=
  model.cycle.seven_le_count model.normalized model.radius_lt_half

theorem boundaryCycleIndex_step_edge (i : Fin model.cycle.count) :
    voronoiDualGraph centers (model.cycle.owner i)
      (model.cycle.owner (model.cycle.next i)) :=
  (RadialBoundaryCycle.BoundaryCycle.boundaryEdge_adjacent model.cycle) (by have h := model.boundary_count_lower; omega) i

theorem pair_mem_boundaryEdges_iff
    (_hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    {i j : Fin m} (hij : i ≠ j) :
    ({i,j} : Finset (Fin m)) ∈ (RadialBoundaryCycle.BoundaryCycle.boundaryEdges model.cycle) ↔
      ∃ p, sqNorm p = 1 ∧ VoronoiCell centers i p ∧ VoronoiCell centers j p :=
  (RadialBoundaryCycle.BoundaryCycle.pair_mem_boundaryEdges_iff model.cycle) model.normalized model.radius_lt_half hij

theorem boundary_pair_faces_eq_one
    (_hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (_hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (_hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    {i j : Fin m} (hij : i ≠ j) {p : Point} (hp : sqNorm p = 1)
    (hi : VoronoiCell centers i p) (hj : VoronoiCell centers j p) :
    (voronoiPairFaces centers i j).card = 1 :=
  DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.boundary_pair_faces_eq_one
    model.normalized model.radius_lt_half hij hp hi hj

end RadialDiagram
end
end DiskCovering.Geometry.UnitDiskVoronoi

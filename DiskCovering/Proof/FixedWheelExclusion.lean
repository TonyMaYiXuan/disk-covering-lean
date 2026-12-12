module

public import DiskCovering.Geometry.Radial.RadialWheelTransport
public import DiskCovering.Proof.StrictCompetitor

@[expose] public section

namespace DiskCovering.Proof
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open Geometry.Radial.UnitDiskVoronoi.RadialWheelTransport Geometry.Wheel.FiniteWheelArea

/-- The actual normalized wheel keeps its boundary labels and the smaller
covering radius until the finite wheel theorem consumes it. -/
theorem no_strict_cover_of_wheel {n k : ℕ} {R : ℝ} {hk : 0 < k} (half : R < 1/2)
    (prepare : ∀ {centers : Fin n → Point} {r : ℝ}, covers n centers r → r < R →
      ∃ (σ : ℝ) (moved : Fin n → Point) (C : BoundaryCycle moved) (central : Fin n),
        r < σ ∧ σ < R ∧ covers n moved σ ∧ NormalizedCover moved R ∧ C.count = k ∧
        (∀ i, i ∈ unitBoundaryCells moved ↔ i ≠ central) ∧
        NoTripleAwayFrom moved R central)
    (exclude : ∀ D : WheelData k, ¬ WheelGeometry D hk R) : NoStrictCover n R := by
  intro centers r hc below
  obtain ⟨σ, moved, C, central, _, hσ, cover, normalized, count, labels, noTriple⟩ :=
    prepare hc below
  have noVoronoi := no_voronoi_triple_of_no_physical normalized.covering noTriple
  obtain ⟨D, geometry⟩ := normalized_wheel_geometry C normalized half cover hσ
    central labels noVoronoi
  have reject {m : ℕ} (same : m = k) {hm : 0 < m} (W : WheelData m)
      (hW : WheelGeometry W hm R) : False := by
    subst m
    exact exclude W hW
  exact reject count D geometry

end DiskCovering.Proof

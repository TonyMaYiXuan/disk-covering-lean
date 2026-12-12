module

public import DiskCovering.N9.Lower.Classification.ScalarGates
public import DiskCovering.Geometry.Radial.RadialArcCapacity

@[expose] public section

/-!
actual 9-disk lower-bound preparation.

Every arbitrary strictly smaller cover is normalized at the fixed candidate
radius, retaining a smaller covering-radius witness.  The number of exterior
cells and absence of a physical outer triple are derived from the actual
boundary arcs and the verified exact scalar gates for this same root.
No wheel, boundary count, or outer-triple exclusion is an input premise.
The final central/outer angle transport remains a separate geometric step.
-/

namespace DiskCovering.N9.Lower.Classification
open Root (radius radius_coarse_bounds)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open Geometry.Radial.UnitDiskVoronoi.RadialArcCapacity

noncomputable section

theorem strict_cover_normalized_wheel_class
    {centers : Fin 9 → Point} {r : ℝ}
    (hc : covers 9 centers r) (hr : r < radius) :
    ∃ (σ : ℝ) (moved : Fin 9 → Point) (C : BoundaryCycle moved) (central : Fin 9),
      r < σ ∧ σ < radius ∧ covers 9 moved σ ∧ NormalizedCover moved radius ∧
      C.count = 8 ∧
      (∀ i, i ∈ unitBoundaryCells moved ↔ i ≠ central) ∧
      NoTripleAwayFrom moved radius central := by
  have hcountBudget : (7 : ℝ) * Real.arcsin radius < Real.pi := by
    have hg := ScalarGates.boundary_count
    dsimp [ScalarGates.a] at hg
    linarith
  have htripleBudget : (5 : ℝ) * Real.arcsin radius + Real.arcsin (2*radius) < Real.pi := by
    have hg := ScalarGates.outer_triple_exclusion
    dsimp [ScalarGates.a, ScalarGates.b] at hg
    linarith
  simpa using Geometry.Radial.UnitDiskVoronoi.RadialArcCapacity.strict_cover_normalized_wheel_class
    (by norm_num : 2 ≤ 9) hc hr radius_coarse_bounds.2
    (by norm_num; exact hcountBudget) (by norm_num; exact htripleBudget)

end
end DiskCovering.N9.Lower.Classification

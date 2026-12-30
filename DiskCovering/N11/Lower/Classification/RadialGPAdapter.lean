module

public import DiskCovering.Geometry.Radial.RadialNormalization
public import DiskCovering.N11.Lower.Classification.RadialCapCore
public import DiskCovering.N11.Lower.Classification.VoronoiReduction

@[expose] public section

/-!
The generic normalization and cap proofs have one common provider; this
module retains the N11 API and its case-specific boundary-count consequence.
-/

namespace DiskCovering.N11.Lower.Classification.RadialGPAdapter11
open Geometry.Basic (sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell unitBoundaryCells unitBoundaryCells_card_lt)
open Geometry.Circle (CircularCap)

open DiskCovering
open Root
open DiskCovering.N11.Lower.Classification.Classification11
open scoped Topology

noncomputable section

theorem core_covers_iff (centers : Fin 11 → Point) (r : ℝ) :
    DiskCovering.N11.Lower.Classification.RadialCapCore.Covers11 centers r ↔ covers 11 centers r :=
  Geometry.Radial.RadialNormalization.core_covers_iff centers r

theorem core_cell_iff {n : ℕ} (centers : Fin n → Point) (i : Fin n) (x : Point) :
    DiskCovering.N11.Lower.Classification.RadialCapCore.Cell centers i x ↔ VoronoiCell centers i x :=
  Geometry.Radial.RadialNormalization.core_cell_iff centers i x

theorem radial_cell_contains_cap {n : ℕ}
    {centers : Fin n → Point} {ρ : ℝ}
    (hc : covers n centers ρ) (hρ : ρ ^ 2 < 1)
    (hwall : ∀ j, sqNorm (centers j) ≤ 1 - ρ ^ 2)
    (i : Fin n) {A C : Point} (hAunit : sqNorm A = 1) (hCunit : sqNorm C = 1)
    (hA : VoronoiCell centers i A) (hC : VoronoiCell centers i C)
    {x : Point} (hx : CircularCap A C x) : VoronoiCell centers i x :=
  Geometry.Radial.RadialNormalization.radial_cell_contains_cap hc hρ hwall i hAunit hCunit hA hC hx

theorem interior_center_fullDimensional {n : ℕ}
    (centers : Fin n → Point) (hinj : Function.Injective centers)
    (hinside : ∀ j, sqNorm (centers j) < 1) (i : Fin n) :
    FullDimensionalCell centers i := by
  simpa only [FullDimensionalCell, VoronoiCellSet] using
    Geometry.Radial.RadialNormalization.interior_center_fullDimensional centers hinj hinside i

theorem strict_cover_has_radially_normalized_gp_eleven
    {centers : Fin 11 → Point} {r : ℝ}
    (hc : covers 11 centers r) (hradius : r < radius) :
    ∃ (σ : ℝ) (moved : Fin 11 → Point),
      r < σ ∧ σ < radius ∧ covers 11 moved σ ∧
      (∀ i, sqNorm (moved i) < 1 - σ ^ 2) ∧ GeneralPosition11 moved := by
  obtain ⟨σ, moved, hrσ, hσradius, hnorm⟩ :=
    Geometry.Radial.RadialNormalization.strict_cover_has_radial_general_position hc hradius
      (by linarith [radius_lt_half])
  exact ⟨σ, moved, hrσ, hσradius, hnorm.covering, hnorm.radial_wall,
    hnorm.distinct, hnorm.no_three_collinear, hnorm.no_four_cocircular,
    hnorm.no_boundary_circumcenter⟩

/-- The old three-way count split contracts to two families because the
normalization has retained all eleven full-dimensional Voronoi cells. -/
theorem strict_cover_eleven_two_families
    {centers : Fin 11 → Point} {r : ℝ}
    (hc : covers 11 centers r) (hradius : r < radius) :
    ∃ (σ : ℝ) (moved : Fin 11 → Point),
      r < σ ∧ σ < radius ∧ covers 11 moved σ ∧ GeneralPosition11 moved ∧
      (∀ i, FullDimensionalCell moved i) ∧
      (∀ i A C, sqNorm A = 1 → sqNorm C = 1 →
        VoronoiCell moved i A → VoronoiCell moved i C →
        ∀ x, CircularCap A C x → VoronoiCell moved i x) ∧
      ((unitBoundaryCells moved).card = 9 ∨ (unitBoundaryCells moved).card = 10) := by
  obtain ⟨σ, moved, hrσ, hσradius, hmovedCover, hwall, hgp⟩ :=
    strict_cover_has_radially_normalized_gp_eleven hc hradius
  have hσsq : σ ^ 2 < 1 := by
    nlinarith [hmovedCover.1, hσradius, radius_lt_half]
  have hBge := boundary_cells_card_ge_nine moved hmovedCover hσradius
  have hBlt := unitBoundaryCells_card_lt moved hmovedCover
    (show 2 * σ < 1 by nlinarith [hσradius, radius_lt_half])
  refine ⟨σ, moved, hrσ, hσradius, hmovedCover, hgp, ?_, ?_, ?_⟩
  · apply interior_center_fullDimensional moved hgp.1
    intro i
    nlinarith [hwall i, sq_nonneg σ]
  · intro i A C hAunit hCunit hA hC x hx
    exact radial_cell_contains_cap hmovedCover hσsq (fun j => (hwall j).le)
      i hAunit hCunit hA hC hx
  · omega

end
end DiskCovering.N11.Lower.Classification.RadialGPAdapter11

module

public import DiskCovering.N6.Lower.Classification.Boundary.ActualCycleFaces
public import DiskCovering.N6.Lower.Classification.ActualShapes
public import DiskCovering.N6.Lower.Classification.Star.StarExclude

@[expose] public section

/-!
The classification is applied to the actual normalized centers and to the
actual complete face family of an arbitrary strict six-disk cover.  The
alternating central face is excluded, leaving the fan and path as the two
remaining geometric obligations.
-/

namespace DiskCovering.N6.Lower.Classification
open DiskCovering.N6.Lower.Classification.Boundary (strict_cover_has_six_cycle_and_real_faces)
open DiskCovering.N6.Lower.Classification.Star (actual_faces_two_types)
open Root (radius)

open Geometry.SixDisk

open Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle

noncomputable section

theorem strict_cover_reduces_to_actual_shape
    {original : Fin 6 → Point} {r : ℝ}
    (hc : covers 6 original r) (hr : r < radius) :
    ∃ (σ : ℝ) (moved : Fin 6 → Point) (C : BoundaryCycle moved)
      (hcount : C.count = 6),
      r < σ ∧ σ < radius ∧ covers 6 moved σ ∧
      NormalizedCover moved radius ∧ Geometry.SixDisk.FiniteShapes.ThreeTypes (cycleFaces C hcount) := by
  obtain ⟨σ, moved, C, hrσ, hσR, hcover, hnorm, _, hcount, _, _⟩ :=
    strict_cover_has_six_cycle_and_real_faces hc hr
  exact ⟨σ, moved, C, hcount, hrσ, hσR, hcover, hnorm,
    actual_faces_three_types hnorm C hcount⟩

/-- Every strict counterexample supplies the same normalized physical
centers, a strictly smaller cover radius, and its complete actual fan/path
face family.  In particular, neither a rotation nor a reversal of the
cyclic labels imposes a geometric reflection symmetry on those centers. -/
theorem strict_cover_reduces_to_fan_or_path
    {original : Fin 6 → Point} {r : ℝ}
    (hc : covers 6 original r) (hr : r < radius) :
    ∃ (σ : ℝ) (moved : Fin 6 → Point) (C : BoundaryCycle moved)
      (hcount : C.count = 6),
      r < σ ∧ σ < radius ∧ covers 6 moved σ ∧
      NormalizedCover moved radius ∧ Geometry.SixDisk.FiniteShapes.TwoTypes (cycleFaces C hcount) := by
  obtain ⟨σ, moved, C, hcount, hrσ, hσR, hcover, hnorm, _⟩ :=
    strict_cover_reduces_to_actual_shape hc hr
  exact ⟨σ, moved, C, hcount, hrσ, hσR, hcover, hnorm,
    actual_faces_two_types hnorm C hcount⟩

end
end DiskCovering.N6.Lower.Classification

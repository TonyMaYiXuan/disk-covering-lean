module

public import DiskCovering.N6.Lower.Classification.StrictReduction
public import DiskCovering.N6.Lower.Classification.Path.AngleCap
public import DiskCovering.Proof.CaseCover
public import DiskCovering.N6.Lower.Classification.Star.StarCycle
public import DiskCovering.Geometry.SixDisk.ShapeTransport

@[expose] public section

namespace DiskCovering.N6.Lower.Classification.ShapeTransport
open Root (radius)
open DiskCovering.Proof (StrictCaseCover)

open Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.SixDisk
open Geometry.SixDisk.FiniteShapes Star.StarCycle
noncomputable section

/-- The final geometric input used by the two analytic exclusions.  Both
records retain one common radius and physical sites; no relaxed record is
postulated as an extra assumption. -/
theorem strict_cover_has_canonical_rods
    {original : Fin 6 → Point} {r : ℝ}
    (hc : covers 6 original r) (hr : r < radius) :
    ∃ σ : ℝ, r < σ ∧ σ < radius ∧
      (Nonempty (FanRods radius σ) ∨ Nonempty (PathRods radius σ)) := by
  obtain ⟨σ, moved, C, hcount, hrσ, hσR, hcover, hnorm, htypes⟩ :=
    strict_cover_reduces_to_fan_or_path hc hr
  refine ⟨σ, hrσ, hσR, ?_⟩
  obtain ⟨offset, reversed, hfan | hpath⟩ := htypes
  · exact Or.inl (fan_rods_of_actual_shape hnorm hcover C hcount (actual_arc_le_asin hnorm C) offset reversed hfan)
  · exact Or.inr (path_rods_of_actual_shape hnorm hcover C hcount (actual_arc_le_asin hnorm C) offset reversed hpath)

inductive RodCase where
  | fan
  | path

/-- The selected branch retains the actual transported rods at the prepared
radius, including the physical centers and face witnesses. -/
def RodRealization (σ : ℝ) (k : RodCase) (model : FanRods radius σ ⊕ PathRods radius σ) : Prop :=
  match k with
  | .fan => ∃ rods, model = .inl rods
  | .path => ∃ rods, model = .inr rods

theorem actual_case_cover : StrictCaseCover 6 radius RodRealization := by
  intro centers r hcover hr
  obtain ⟨σ, hrσ, hσ, hfan | hpath⟩ := strict_cover_has_canonical_rods hcover hr
  · obtain ⟨fan⟩ := hfan
    exact ⟨σ, .fan, .inl fan, hrσ, hσ, ⟨fan, rfl⟩⟩
  · obtain ⟨path⟩ := hpath
    exact ⟨σ, .path, .inr path, hrσ, hσ, ⟨path, rfl⟩⟩

end
end DiskCovering.N6.Lower.Classification.ShapeTransport

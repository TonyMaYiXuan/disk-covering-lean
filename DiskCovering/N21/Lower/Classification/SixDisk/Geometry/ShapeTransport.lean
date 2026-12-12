module

public import DiskCovering.N21.Lower.Classification.SixDisk.Geometry.StrictReduction
public import DiskCovering.N21.Lower.Classification.SixDisk.Geometry.ArcCoordinates
public import DiskCovering.Geometry.SixDisk.ShapeTransport

@[expose] public section

namespace DiskCovering.N21.Lower.Classification.SixDisk.Geometry.ShapeTransport

open DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.SixDisk
open DiskCovering.Geometry.SixDisk.FiniteShapes DiskCovering.N21.Lower.Classification.SixDisk.Geometry.ArcCoordinates
noncomputable section

/-- The complete real cover supplies one of all three certified rod systems.
No shape, face witness, cyclic order, or reflection symmetry is assumed. -/
theorem strict_cover_has_canonical_rods
    {original : Fin 6 → Point} {r : ℝ}
    (hc : covers 6 original r) (hr : r < threshold) :
    ∃ σ : ℝ, r < σ ∧ σ < threshold ∧
      (Nonempty (FanRods threshold σ) ∨ Nonempty (PathRods threshold σ) ∨ Nonempty (EarsRods threshold σ)) := by
  obtain ⟨σ, moved, C, hcount, hrσ, hσR, hcover, hnorm, htypes⟩ :=
    strict_cover_reduces_to_actual_shape hc hr
  refine ⟨σ, hrσ, hσR, ?_⟩
  obtain ⟨offset, reversed, hfan | hpath | hears⟩ := htypes
  · exact Or.inl (fan_rods_of_actual_shape hnorm hcover C hcount (actual_arc_le_asin hnorm C) offset reversed hfan)
  · exact Or.inr (Or.inl
      (path_rods_of_actual_shape hnorm hcover C hcount (actual_arc_le_asin hnorm C) offset reversed hpath))
  · exact Or.inr (Or.inr
      (ears_rods_of_actual_shape hnorm hcover C hcount (actual_arc_le_asin hnorm C) offset reversed hears))

end
end DiskCovering.N21.Lower.Classification.SixDisk.Geometry.ShapeTransport

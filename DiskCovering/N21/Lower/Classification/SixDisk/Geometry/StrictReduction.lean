module

public import DiskCovering.N21.Lower.Classification.SixDisk.Geometry.ActualCycleFaces
public import DiskCovering.N21.Lower.Classification.SixDisk.Geometry.ActualShapes

@[expose] public section

namespace DiskCovering.N21.SixDisk.Geometry

open DiskCovering.SixDisk

open DiskCovering.RadialNormalization
open DiskCovering.UnitDiskVoronoi
open DiskCovering.UnitDiskVoronoi.RadialBoundaryCycle

noncomputable section

theorem strict_cover_reduces_to_actual_shape
    {original : Fin 6 → Point} {r : ℝ}
    (hc : covers 6 original r) (hr : r < threshold) :
    ∃ (σ : ℝ) (moved : Fin 6 → Point) (C : BoundaryCycle moved)
      (hcount : C.count = 6),
      r < σ ∧ σ < threshold ∧ covers 6 moved σ ∧
      NormalizedCover moved threshold ∧ FiniteShapes.ThreeTypes (cycleFaces C hcount) := by
  obtain ⟨σ, moved, C, hrσ, hσR, hcover, hnorm, _, hcount, _, _⟩ :=
    strict_cover_has_six_cycle_and_real_faces hc hr
  exact ⟨σ, moved, C, hcount, hrσ, hσR, hcover, hnorm,
    actual_faces_three_types hnorm C hcount⟩

end
end DiskCovering.N21.SixDisk.Geometry

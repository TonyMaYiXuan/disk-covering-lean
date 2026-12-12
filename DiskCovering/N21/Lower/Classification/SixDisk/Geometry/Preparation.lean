module

public import DiskCovering.Basic
public import DiskCovering.Geometry.Radial.RadialBoundaryRegularity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! A normalized arbitrary six-disk cover has one genuine short boundary arc
per boundary owner. The critical threshold here is above one half, so this uses
the parameterized arc theorem instead of the smaller-threshold wheel regime. -/

namespace DiskCovering.N21.Lower.Classification.SixDisk.Geometry
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell unitBoundaryCells)

open DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryArc
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryRegularity
noncomputable section

/-- The elementary six-disk obstruction used only in the 21-disk lower bound. -/
def threshold : ℝ := 5 / 9

theorem radius_lt_one : threshold < 1 := by norm_num [threshold]

theorem radius_lt_fourteen_twentyfifths : threshold < (14 / 25 : ℝ) := by
  norm_num [threshold]

theorem radius_lt_sin_pi_div_five : threshold < Real.sin (Real.pi * (1 / 5 : ℝ)) := by
  have hs := Real.sin_gt_sub_cube (x := (3 / 5 : ℝ)) (by norm_num)
  have hsin : (14 / 25 : ℝ) < Real.sin (3 / 5 : ℝ) := by nlinarith [hs]
  have hmono : Real.sin (3 / 5 : ℝ) < Real.sin (Real.pi / 5) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_gt_three])
  have heq : Real.pi * (1 / 5 : ℝ) = Real.pi / 5 := by ring
  rw [heq]
  exact lt_trans radius_lt_fourteen_twentyfifths (lt_trans hsin hmono)

/-- From any strict improvement, get a normalized actual cover and, for every
actual boundary-owning cell, a single positive lifted interval containing all
of that cell's boundary points. No symmetry or boundary count is assumed. -/
theorem strict_cover_has_single_boundary_arcs
    {centers : Fin 6 → Point} {r : ℝ}
    (hc : covers 6 centers r) (hr : r < threshold) :
    ∃ (σ : ℝ) (moved : Fin 6 → Point),
      r < σ ∧ σ < threshold ∧ covers 6 moved σ ∧ NormalizedCover moved threshold ∧
      ∀ i, i ∈ unitBoundaryCells moved →
        ∃ anchor lo upper, anchor ∈ Set.Icc (0 : ℝ) 1 ∧
          VoronoiCell moved i (boundaryPoint anchor) ∧ lo < upper ∧
          upper - lo < 1 / 5 ∧
          liftedCellTurns moved i anchor (1 / 5) = Set.Icc lo upper ∧
          ∀ p, sqNorm p = 1 → VoronoiCell moved i p →
            ∃ v ∈ Set.Icc lo upper, boundaryPoint v = p := by
  obtain ⟨σ, moved, hrσ, hσR, hcover, hnorm⟩ :=
    strict_cover_has_fixed_radial_general_position hc hr radius_lt_one
  refine ⟨σ, moved, hrσ, hσR, hcover, hnorm, ?_⟩
  intro i hi
  exact single_positive_boundary_arc hnorm (by norm_num) (by norm_num)
    radius_lt_sin_pi_div_five i hi


end
end DiskCovering.N21.Lower.Classification.SixDisk.Geometry

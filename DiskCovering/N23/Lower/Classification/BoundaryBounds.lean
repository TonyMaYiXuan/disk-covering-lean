module

public import DiskCovering.N23.Lower.Classification.RealVoronoi
public import DiskCovering.Energy.Analytic.RadialBoundaryArcBounds

@[expose] public section

namespace DiskCovering.N23.Lower.Classification
open Root (U U_lt_quarter boundarySineLo boundary_sine_check gapCap gapCap_pos upperRadiusQ)
open Geometry.Radial (RadialStrictVoronoiCover)

open scoped BigOperators

theorem U_lt_boundary_sine : U < Real.sin (Real.pi * (gapCap : ℝ)) := by
  exact Energy.Analytic.RadialStrictVoronoiCover.radius_lt_sin_of_check boundary_sine_check
    (by norm_num [upperRadiusQ, boundarySineLo])

namespace StrictVoronoiCover

variable (D : StrictVoronoiCover)

theorem arc_lt_gapCap (i : Fin D.B) : (Energy.Analytic.RadialStrictVoronoiCover.arc D) i < (gapCap : ℝ) :=
  (Energy.Analytic.RadialStrictVoronoiCover.arc_lt_of_radius_lt_sin D) gapCap_pos.le
    (D.rho_lt.trans U_lt_boundary_sine) i

theorem thirteen_le_boundary : 13 ≤ D.B :=
  (Energy.Analytic.RadialStrictVoronoiCover.boundary_count_gt D (k := 12)) gapCap_pos.le D.arc_lt_gapCap
    (by norm_num [gapCap])

noncomputable abbrev I : ℕ := D.interiorSites.card

theorem boundary_add_interior : D.B + D.I = D.m :=
  Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D

theorem boundary_add_eight_le : D.B + 8 ≤ D.m := by
  have h := Geometry.Rod.TwoLayerBoundaryCount.boundary_add_eight_le
    D.covering D.rho_lt U_lt_quarter
  rw [D.boundary_count]
  exact h

theorem eight_le_interior : 8 ≤ D.I := by
  have hsum := D.boundary_add_interior
  have hbound := D.boundary_add_eight_le
  omega

theorem boundary_le_fifteen : D.B ≤ 15 := by
  have hbound := D.boundary_add_eight_le
  have hbudget := D.within_budget
  omega

theorem boundary_count_range : D.B = 13 ∨ D.B = 14 ∨ D.B = 15 := by
  have hlo := D.thirteen_le_boundary
  have hhi := D.boundary_le_fifteen
  omega

theorem twentyone_le_sites : 21 ≤ D.m := by
  have hlo := D.thirteen_le_boundary
  have hbound := D.boundary_add_eight_le
  omega

theorem interior_count_range : 8 ≤ D.I ∧ D.I ≤ 10 := by
  have hsum := D.boundary_add_interior
  have hB := D.thirteen_le_boundary
  have hm := D.within_budget
  exact ⟨D.eight_le_interior, by omega⟩

/-- The fifteen-owner case already uses every allowed physical site. -/
theorem fifteen_owner_counts (hB : D.B = 15) : D.m = 23 ∧ D.I = 8 := by
  have hsum := D.boundary_add_interior
  have hI := D.eight_le_interior
  have hm := D.within_budget
  omega

end StrictVoronoiCover
end DiskCovering.N23.Lower.Classification

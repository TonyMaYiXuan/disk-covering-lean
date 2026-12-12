module

public import DiskCovering.N30.Root.Comparison
public import DiskCovering.N30.Configuration
public import DiskCovering.Energy.Analytic.RadialBoundaryArcBounds
public import DiskCovering.Proof.StrictCompetitor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace DiskCovering.N30.Lower.Classification
open Root (upperRadius upperRadiusQ)
open DiskCovering.Proof (NoStrictCover)
open Geometry.Radial (RadialStrictVoronoiCover reduce_strict_radial_voronoi_cover)

open Energy.Analytic.RadialStrictVoronoiCover Geometry.Radial.RadialStrictVoronoiCover

/-- A rational turn cap, shared by all of the original boundary arcs. -/
theorem owner_arc_cap {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (i : Fin D.B) : (Energy.Analytic.RadialStrictVoronoiCover.arc D) i < 7 / 100 := by
  refine (Energy.Analytic.RadialStrictVoronoiCover.arc_lt_of_radius_lt_sin D (cap := 7 / 100)) (by norm_num) ?_ i
  have hnum : upperRadius < (2199 / 10000 : ℝ) - (2199 / 10000 : ℝ)^3 / 6 := by
    norm_num [upperRadius, upperRadiusQ]
  have hs := Real.sin_gt_sub_cube (show (0 : ℝ) < 2199 / 10000 by norm_num)
  have hmono : Real.sin (2199 / 10000 : ℝ) ≤ Real.sin (Real.pi * (7 / 100)) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_d4])
  exact hU.trans (hnum.trans (hs.trans_le hmono))

theorem fifteen_le_owners {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) : 15 ≤ D.B :=
  (Energy.Analytic.RadialStrictVoronoiCover.boundary_count_gt D (k := 14)) (by norm_num) (owner_arc_cap D hU) (by norm_num)

/-- Any disk covering at radius below 39/100 needs at least eight boundary disks
and a further disk for its interior. The boundary count applies after radial preparation. -/
theorem nine_le_of_small_cover {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (hc : covers n c r) (hr : r < 39 / 100) : 9 ≤ n := by
  obtain ⟨D, _⟩ := reduce_strict_radial_voronoi_cover hc hr (by norm_num)
  have hs := Real.sin_gt_sub_cube (show (0 : ℝ) < 3 / 7 by norm_num)
  have hsin : (39 / 100 : ℝ) < Real.sin (Real.pi * (1 / 7)) := by
    have hm : Real.sin (3 / 7 : ℝ) ≤ Real.sin (Real.pi * (1 / 7)) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_d2])
    exact (show (39 / 100 : ℝ) < 3 / 7 - (3 / 7 : ℝ)^3 / 6 by norm_num).trans
      (hs.trans_le hm)
  have hcount := (Energy.Analytic.RadialStrictVoronoiCover.boundary_count_gt D (k := 7)) (by norm_num : (0 : ℝ) ≤ 1 / 7)
    ((Energy.Analytic.RadialStrictVoronoiCover.arc_lt_of_radius_lt_sin D) (by norm_num) (D.rho_lt.trans hsin)) (by norm_num)
  have hmore := D.boundary_count_lt_budget
  omega

/-- The original nonowners cover the closed central disk, at their actual radius.
Projection and rescaling preserve the original label count. -/
theorem nine_le_interior {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) : 9 ≤ D.interiorSites.card := by
  have hpos : 0 < 1 - 2 * upperRadius := by norm_num [upperRadius, upperRadiusQ]
  have hle : 1 - 2 * upperRadius ≤ 1 := by norm_num [upperRadius, upperRadiusQ]
  have hcover := Geometry.Rod.TwoLayerBoundaryCount.central_cover D.covering hpos hle (by linarith)
  apply nine_le_of_small_cover hcover
  apply (div_lt_iff₀ hpos).mpr
  exact hU.trans (by norm_num [upperRadius, upperRadiusQ])

theorem owner_budget {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) : 15 ≤ D.B ∧ D.B + 9 ≤ D.m := by
  have hcount := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
  have hinterior := nine_le_interior D hU
  exact ⟨fifteen_le_owners D hU, by omega⟩

theorem no_strict_cover_le_twenty_three {n : ℕ} (hn : n ≤ 23) : NoStrictCover n upperRadius := by
  intro c r hc hr
  obtain ⟨D, _⟩ := reduce_strict_radial_voronoi_cover hc hr (by norm_num [upperRadius, upperRadiusQ])
  obtain ⟨hB, hI⟩ := owner_budget D D.rho_lt
  have hbudget := D.within_budget
  omega

end DiskCovering.N30.Lower.Classification

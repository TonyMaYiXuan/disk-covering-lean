module

public import DiskCovering.N26.Lower.Minimality.Central

@[expose] public section

namespace DiskCovering.N26.Lower.Classification
open DiskCovering.N26.Lower.Exact (workingUpper noStrictCover_of_le_count)
open DiskCovering.Proof (NoStrictCover)
open Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering

/-- This count concerns the cyclic owners extracted from the original strict competitor. -/
theorem fourteen_le_boundary {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hR : R ≤ workingUpper) : 14 ≤ D.B := by
  have hr := D.rho_lt.trans_le hR
  have ha := (Energy.Analytic.RadialStrictVoronoiCover.arc_lt_of_radius_lt_sin D (cap := (1 / 13 : ℝ))) (by norm_num)
    (hr.trans DiskCovering.N26.Lower.Minimality.cap_lt_sin_thirteenth)
  have hc : 13 < D.B := (Energy.Analytic.RadialStrictVoronoiCover.boundary_count_gt D (k := 13)) (by norm_num : (0 : ℝ) ≤ 1 / 13)
    ha (by norm_num)
  omega

/-- Minimality upgrades the budget of a prepared diagram to an exact site count. -/
theorem sites_eq_twentySix {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
    (hR : R ≤ workingUpper) (small : NoStrictCover 25 workingUpper) : D.m = 26 := by
  have hb := D.within_budget
  by_contra hne
  have hm : D.m ≤ 25 := by omega
  exact noStrictCover_of_le_count hm small D.center D.rho D.covering (D.rho_lt.trans_le hR)

end DiskCovering.N26.Lower.Classification

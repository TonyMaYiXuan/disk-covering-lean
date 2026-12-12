module

public import DiskCovering.N24.Lower.Minimality.OwnerCount
public import DiskCovering.Proof.StrictCompetitor

@[expose] public section

namespace DiskCovering.N24.Lower.Minimality
open DiskCovering.Proof (NoStrictCover)
open Geometry.Radial (RadialStrictVoronoiCover reduce_strict_radial_voronoi_cover)

theorem at_least_twenty_one {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hR : R ≤ comparisonRadius) : 21 ≤ D.m := by
  have hl := thirteen_le_boundary D (D.rho_lt.le.trans hR)
  have hu := boundary_plus_eight_le D (D.rho_lt.le.trans hR)
  omega

theorem exclude_at_most_twenty {n : ℕ} (hn : n ≤ 20) : NoStrictCover n comparisonRadius := by
  intro c r hc hr
  obtain ⟨D, _⟩ := reduce_strict_radial_voronoi_cover hc hr
    (lt_trans comparison_lt_quarter (by norm_num))
  have hm := at_least_twenty_one D le_rfl
  have hb := D.within_budget
  omega

/-- Every smaller-cardinality competitor above the trivial cutoff must have
one of these three genuine owner counts. Both the perturbed radius and the
original budget are retained. -/
theorem fewer_centers_cases {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hR : R ≤ comparisonRadius) (hn : D.m ≤ 23) :
    21 ≤ D.m ∧ (D.B = 13 ∨ D.B = 14 ∨ D.B = 15) := by
  have hl := thirteen_le_boundary D (D.rho_lt.le.trans hR)
  have hu := boundary_plus_eight_le D (D.rho_lt.le.trans hR)
  exact ⟨at_least_twenty_one D hR, by omega⟩

end DiskCovering.N24.Lower.Minimality

module

public import DiskCovering.N24.Lower.Minimality.LiftBudget
public import DiskCovering.N24.Lower.B14.M23Close

@[expose] public section

namespace DiskCovering.N24.Lower.Minimality
open DiskCovering.Proof (NoStrictCover)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover reduce_strict_radial_voronoi_cover)
noncomputable section

theorem full_budget {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hR : R≤comparisonRadius) : 24≤D.m := by
  by_contra! hs
  let E := reindexBudget D 24 (by omega)
  have he : E.m≤23 := by change D.m≤23; omega
  have hb := fewer_forces_fourteen E hR he
  have := DiskCovering.N24.Lower.B14.twenty_four_le E hR hb
  omega

theorem exclude_at_most_twenty_three {n : ℕ} (hn : n≤23) : NoStrictCover n comparisonRadius := by
  intro c r hc h
  obtain ⟨D,_⟩ := reduce_strict_radial_voronoi_cover hc h (comparison_lt_quarter.trans (by norm_num))
  have := full_budget D le_rfl
  have := D.within_budget
  omega

/-- Independent comparison against every 23-disk cover, in the N24 proof. -/
theorem radius23_lower : comparisonRadius ≤ optimalRadius 23 :=
  radius23_of_b14 (fun hn D hb => by
    have := full_budget D le_rfl
    have := D.within_budget
    omega)

end
end DiskCovering.N24.Lower.Minimality

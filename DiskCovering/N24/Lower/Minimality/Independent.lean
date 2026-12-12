module

public import DiskCovering.N24.Lower.Minimality.FewerCenters
public import DiskCovering.N24.Lower.Minimality.B13OwnerArea
public import DiskCovering.N24.Lower.Minimality.B15Area

@[expose] public section

namespace DiskCovering.N24.Lower.Minimality
open DiskCovering.Proof (NoStrictCover lower_bound_of_no_strict_cover)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover reduce_strict_radial_voronoi_cover)

theorem fewer_cases_14_15 {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hR : R ≤ comparisonRadius) (hm : D.m ≤ 23) : D.B = 14 ∨ D.B = 15 := by
  rcases (fewer_centers_cases D hR hm).2 with h | h | h
  · have hl := B13OwnerArea.twenty_four_le D hR h
    omega
  · exact Or.inl h
  · exact Or.inr h

theorem exclude_at_most_twenty_one {n : ℕ} (hn : n ≤ 21) :
    NoStrictCover n comparisonRadius := by
  intro c r hc hr
  obtain ⟨D,_⟩ := reduce_strict_radial_voronoi_cover hc hr
    (comparison_lt_quarter.trans (by norm_num))
  have h := D.within_budget
  have hB := fewer_cases_14_15 D le_rfl (by omega)
  have hI := boundary_plus_eight_le D D.rho_lt.le
  omega

def SmallBranchExcluded (B : ℕ) : Prop :=
  ∀ {n : ℕ}, n ≤ 23 → ∀ D : RadialStrictVoronoiCover n comparisonRadius, D.B = B → False

theorem no_strict_cover_of_two_exclusions (h14 : SmallBranchExcluded 14)
    (h15 : SmallBranchExcluded 15) {n : ℕ} (hn : n ≤ 23) : NoStrictCover n comparisonRadius := by
  intro c r hc hr
  obtain ⟨D,_⟩ := reduce_strict_radial_voronoi_cover hc hr
    (comparison_lt_quarter.trans (by norm_num))
  rcases fewer_cases_14_15 D le_rfl (D.within_budget.trans hn) with hb | hb
  · exact h14 hn D hb
  · exact h15 hn D hb

theorem radius23_of_two_exclusions (h14 : SmallBranchExcluded 14)
    (h15 : SmallBranchExcluded 15) : comparisonRadius ≤ optimalRadius 23 := by
  have hone : feasible 23 1 := by
    refine ⟨fun _ => (0,0), by norm_num, ?_⟩
    intro p hp
    exact ⟨0,by simpa [inUnitDisk] using hp⟩
  apply le_csInf (show {r : ℝ | feasible 23 r}.Nonempty from ⟨1,hone⟩)
  intro r hr
  exact lower_bound_of_no_strict_cover (no_strict_cover_of_two_exclusions h14 h15 le_rfl) hr

theorem fewer_forces_fourteen {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hR : R ≤ comparisonRadius) (hm : D.m ≤ 23) : D.B=14 := by
  rcases fewer_cases_14_15 D hR hm with h | h
  · exact h
  · have := B15Area.twenty_four_le D hR h
    omega

theorem radius23_of_b14 (h : SmallBranchExcluded 14) : comparisonRadius ≤ optimalRadius 23 :=
  radius23_of_two_exclusions h (fun hn D hb => by
    have := B15Area.twenty_four_le D le_rfl hb
    have := D.within_budget
    omega)

end DiskCovering.N24.Lower.Minimality

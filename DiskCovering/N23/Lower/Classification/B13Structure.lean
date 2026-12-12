module

public import DiskCovering.N23.Lower.Classification.EarBudget
public import DiskCovering.N23.Lower.Classification.FaceArea

@[expose] public section

/-! Counts of the actual B13 competitor, after the single-deep eight-rim
ear estimate. No invocation of another disk count or padding is used. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover

open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem b13_complete_counts (hB : D.B = 13) :
    D.m = 23 ∧ D.I = 10 ∧ D.outsideCentral.card = 0 ∧ D.capCount = 0 ∧
      ((D.centralShell.card = 8 ∧ D.centralDeep.card = 2) ∨
       (D.centralShell.card = 9 ∧ D.centralDeep.card = 1)) := by
  have hcases := D.b13_central_cases hB
  have hsplit := D.interior_split
  have hsize := D.boundary_add_interior
  have hbudget := D.within_budget
  have hcaps := D.b13_capCount_zero hB
  rcases hcases with ⟨hs,hz,hzq⟩ | ⟨hs,hz,hq⟩
  · have hnot : D.centralDeep.card ≠ 1 := by
      intro hz1
      exact EarStar.b13_single_deep_eight_false D hB hs hz1
    omega
  · omega

theorem b13_no_outside (hB : D.B = 13) : D.outsideCentral.card = 0 :=
  (D.b13_complete_counts hB).2.2.1

theorem b13_all_fans_le_two (hB : D.B = 13) (i : Fin D.centralBoundary.size) :
    D.fanLength i ≤ 2 := by
  simpa only [hB] using D.fanLength_bound (D.b13_no_outside hB) i

theorem b13_all_fans_sum (hB : D.B = 13) : ∑ i, D.fanLength i = 13 := by
  simpa only [hB] using D.fanLength_sum (D.b13_no_outside hB) (D.b13_capCount_zero hB)

theorem b13_full_face_count (hB : D.B = 13) : Fintype.card D.Face = 31 := by
  have h := D.full_face_count
  have hm := (D.b13_complete_counts hB).1
  omega

theorem b13_degree_sum_exact (hB : D.B = 13) :
    (∑ i ∈ D.interiorSites, D.degree i) + D.centralShell.card = 67 := by
  have h := D.b13_degree_census hB (D.b13_no_outside hB)
  have hI := (D.b13_complete_counts hB).2.1
  omega

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover

module

public import DiskCovering.N20.Upper.Cover
import DiskCovering.N20.Lower.Bound

@[expose] public section

namespace DiskCovering.N20

theorem radius_le_of_feasible {s : ℝ} (hs : feasible 20 s) : radius ≤ s := by
  by_contra! hstrict
  obtain ⟨c, hc⟩ := hs
  have hU : radius ≤ Classification.radiusUpper := by
    simpa [Classification.radiusUpper, Classification.radiusUpperQ] using radius_lt_searchBound.le
  obtain ⟨D, _⟩ := Classification.from_cover hc hstrict hU
  obtain ⟨out⟩ := Classification.Census.actual D
  exact Exclusion.target out.index out.row out.actual_row out.valid out.realized
    D.workingRadius_pos.le D.below_ceiling

theorem optimalRadius_20 : optimalRadius 20 = radius :=
  optimalRadius_eq_of_feasible_of_lower_bound ⟨centers, covers_optimal⟩
    (fun _ hs => radius_le_of_feasible hs)

end DiskCovering.N20

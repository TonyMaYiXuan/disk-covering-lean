module

public import DiskCovering.N20.Lower.Classification.Census
public import DiskCovering.N20.Lower.Classification.Exclusion
public import DiskCovering.Proof.StrictCompetitor

@[expose] public section

namespace DiskCovering.N20.Lower

/-- No strict competitor exists below the canonical radius for 20 disks. -/
public theorem no_strict_cover : DiskCovering.Proof.NoStrictCover 20 radius := by
  intro c s hc hstrict
  have hU : radius ≤ Classification.radiusUpper := by
    simpa [Classification.radiusUpper, Classification.radiusUpperQ] using
      Root.radius_lt_searchBound.le
  obtain ⟨D, _⟩ := Classification.from_cover hc hstrict hU
  obtain ⟨out⟩ := Classification.Census.actual D
  exact Classification.Exclusion.target out.index out.row out.actual_row out.valid out.realized
    D.workingRadius_pos.le D.below_ceiling

end DiskCovering.N20.Lower

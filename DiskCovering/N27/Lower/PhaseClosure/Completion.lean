module

public import DiskCovering.N27.Lower.B16.PhaseClosure.B16FirstExclusion
public import DiskCovering.N27.Lower.B16.PhaseClosure.B16SecondExclusion
public import DiskCovering.N27.Lower.B17.PhaseClosure.B17Exclusion

@[expose] public section

/-! Count-only exclusions for the four complete phase parents.
The final theorem has no ActualHit, path, angular-domain, finite-frontier
or certificate-validity assumption. Those are derived inside each proof
from one ActualCanonicalParent.actual_data and the original competitor.
-/
namespace DiskCovering.N27.PhaseClosure.Completion

theorem first : Goals.Excluded Goals.first := B16FirstExclusion.excluded
theorem second : Goals.Excluded Goals.second := B16SecondExclusion.excluded
theorem third : Goals.Excluded Goals.third := B17Exclusion.third
theorem fourth : Goals.Excluded Goals.fourth := B17Exclusion.fourth

theorem allFour : Goals.allFour := ⟨first,second,third,fourth⟩





end DiskCovering.N27.PhaseClosure.Completion

module

public import DiskCovering.N27.Lower.B16.PhaseClosure.Bundle02
public import DiskCovering.N27.Lower.B17.PhaseClosure.B17Exclusion

@[expose] public section

/-! Count-only exclusions for the four complete phase parents.
The final theorem has no ActualHit, path, angular-domain, finite-frontier
or certificate-validity assumption. Those are derived inside each proof
from one ActualCanonicalParent.actual_data and the original competitor.
-/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.Completion

theorem first : DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.Excluded DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.first := B16.PhaseClosure.B16FirstExclusion.excluded
theorem second : DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.Excluded DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.second := B16.PhaseClosure.B16SecondExclusion.excluded
theorem third : DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.Excluded DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.third := B17.PhaseClosure.B17Exclusion.third
theorem fourth : DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.Excluded DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.fourth := B17.PhaseClosure.B17Exclusion.fourth

theorem allFour : DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.allFour := ⟨first,second,third,fourth⟩





end DiskCovering.N27.Lower.Residual.PhaseClosure.Completion

module

public import DiskCovering.N20.Lower.Classification.NormalForms.ActualAnnulus
public import DiskCovering.N20.Lower.Classification.ProofInterface

@[expose] public section

/-! The actual continuous-to-finite census, with no extra hypothesis.
The same strict competitor supplies its supported core, all caps and fans,
all original face witnesses, the necessary windows and origin filter, and
the literal ordered realization of an original complete target network. -/

namespace DiskCovering.N20.Lower.Classification.Census

theorem actual : DiskCovering.N20.Lower.Classification.ProofInterface.CensusGoal := by
  intro D
  have hRU : radius ≤ radiusUpper := by
    simpa [radiusUpper,radiusUpperQ] using Root.radius_lt_searchBound.le
  obtain ⟨P⟩ := NormalForms.ActualAnnulus.actual_labelled_presentation D hRU
  exact P.toCensusOutput

end DiskCovering.N20.Lower.Classification.Census

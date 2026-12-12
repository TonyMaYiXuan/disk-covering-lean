module

public import DiskCovering.N29.Lower.B18.OffsetNearReplay
public import DiskCovering.N29.Lower.B18.OffsetFarReplay
meta import DiskCovering.N29.Lower.B18.OffsetNearReplay
meta import DiskCovering.N29.Lower.B18.OffsetFarReplay

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset

open Exact.Interval

private theorem fixed_checked :
    rowRun ⟨351/100,22/5⟩ outerCap 32=true ∧ rowRun ⟨151/100,351/100⟩ shellCap 32=true := by
  native_decide

/-- The two moving subtrees join at the first exact split of the original radial domain. -/
theorem checks_compiled : allChecks=true :=
  Bool.and_eq_true_iff.mpr ⟨fixed_checked.1,
    Bool.and_eq_true_iff.mpr ⟨fixed_checked.2,split_domain lower_radial_checked upper_radial_checked⟩⟩

end DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset

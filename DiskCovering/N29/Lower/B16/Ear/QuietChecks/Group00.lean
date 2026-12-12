module

public import DiskCovering.N29.Lower.B16.Ear.QuietRows
meta import DiskCovering.N29.Lower.B16.Ear.QuietRows

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.QuietChecks.Classification.SixteenSingleEar.Ten.Quiet.Grid
open DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet.Grid (firstQuadrant rowPair)

theorem checkedQuarter000 : firstQuadrant 0 := by native_decide

theorem checkedBlock001A : rowPair 1 0 := by native_decide

theorem checkedBlock001B : rowPair 1 1 := by native_decide

end DiskCovering.N29.Lower.B16.Ear.QuietChecks.Classification.SixteenSingleEar.Ten.Quiet.Grid

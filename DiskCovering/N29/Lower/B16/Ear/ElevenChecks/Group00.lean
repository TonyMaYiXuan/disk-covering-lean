module

public import DiskCovering.N29.Lower.B16.Ear.ElevenRows
meta import DiskCovering.N29.Lower.B16.Ear.ElevenRows
import DiskCovering.N29.Lower.B16.Ear.ElevenChecksNative
meta import DiskCovering.N29.Lower.B16.Ear.ElevenChecksNative

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.ElevenChecks.Classification.SixteenSingleEar.Eleven
open DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven (firstRow rowCheck)

theorem checkedFirst000 : firstRow 0 :=
  DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.Native.firstRow_of_fast (by native_decide)

theorem checkedBlock001 : rowCheck 1 :=
  DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.Native.rowCheck_of_fast (by native_decide)

theorem checkedBlock002 : rowCheck 2 :=
  DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.Native.rowCheck_of_fast (by native_decide)

theorem checkedBlock003 : rowCheck 3 :=
  DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.Native.rowCheck_of_fast (by native_decide)

theorem checkedBlock004 : rowCheck 4 :=
  DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.Native.rowCheck_of_fast (by native_decide)

end DiskCovering.N29.Lower.B16.Ear.ElevenChecks.Classification.SixteenSingleEar.Eleven

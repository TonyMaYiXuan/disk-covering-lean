module

public import DiskCovering.N29.Lower.B16.Ear.ElevenRows
meta import DiskCovering.N29.Lower.B16.Ear.ElevenRows
import DiskCovering.N29.Lower.B16.Ear.ElevenChecksNative
meta import DiskCovering.N29.Lower.B16.Ear.ElevenChecksNative

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.ElevenChecks.Classification.SixteenSingleEar.Eleven
open DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven (firstRow rowCheck)

theorem checkedBlock045 : rowCheck 45 :=
  DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.Native.rowCheck_of_fast (by native_decide)

theorem checkedBlock046 : rowCheck 46 :=
  DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.Native.rowCheck_of_fast (by native_decide)

theorem checkedBlock047 : rowCheck 47 :=
  DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.Native.rowCheck_of_fast (by native_decide)

theorem checkedFirst001 : firstRow 1 :=
  DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.Native.firstRow_of_fast (by native_decide)

theorem checkedFirst002 : firstRow 2 :=
  DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.Native.firstRow_of_fast (by native_decide)

end DiskCovering.N29.Lower.B16.Ear.ElevenChecks.Classification.SixteenSingleEar.Eleven

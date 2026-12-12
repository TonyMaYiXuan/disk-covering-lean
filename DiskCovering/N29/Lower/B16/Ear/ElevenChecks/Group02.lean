module

public import DiskCovering.N29.Lower.B16.Ear.ElevenRows
meta import DiskCovering.N29.Lower.B16.Ear.ElevenRows
import DiskCovering.N29.Lower.B16.Ear.ElevenChecksNative
meta import DiskCovering.N29.Lower.B16.Ear.ElevenChecksNative

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.ElevenChecks.Classification.SixteenSingleEar.Eleven
open DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven (rowCheck)

theorem checkedBlock010 : rowCheck 10 :=
  DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.Native.rowCheck_of_fast (by native_decide)

theorem checkedBlock011 : rowCheck 11 :=
  DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.Native.rowCheck_of_fast (by native_decide)

theorem checkedBlock012 : rowCheck 12 :=
  DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.Native.rowCheck_of_fast (by native_decide)

theorem checkedBlock013 : rowCheck 13 :=
  DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.Native.rowCheck_of_fast (by native_decide)

theorem checkedBlock014 : rowCheck 14 :=
  DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.Native.rowCheck_of_fast (by native_decide)

end DiskCovering.N29.Lower.B16.Ear.ElevenChecks.Classification.SixteenSingleEar.Eleven

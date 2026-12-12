module

public import DiskCovering.N29.Lower.B16.Ear.ElevenRows
meta import DiskCovering.N29.Lower.B16.Ear.ElevenRows
import DiskCovering.N29.Lower.B16.Ear.ElevenChecksNative
meta import DiskCovering.N29.Lower.B16.Ear.ElevenChecksNative

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.ElevenChecks.Classification.SixteenSingleEar.Eleven
open DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven (firstRow)

theorem checkedFirst003 : firstRow 3 :=
  DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.Native.firstRow_of_fast (by native_decide)

theorem checkedFirst004 : firstRow 4 :=
  DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.Native.firstRow_of_fast (by native_decide)

theorem checkedFirst005 : firstRow 5 :=
  DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.Native.firstRow_of_fast (by native_decide)

theorem checkedFirst006 : firstRow 6 :=
  DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.Native.firstRow_of_fast (by native_decide)

theorem checkedFirst007 : firstRow 7 :=
  DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.Native.firstRow_of_fast (by native_decide)

end DiskCovering.N29.Lower.B16.Ear.ElevenChecks.Classification.SixteenSingleEar.Eleven

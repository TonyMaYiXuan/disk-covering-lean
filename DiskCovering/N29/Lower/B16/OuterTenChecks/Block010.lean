module

public import DiskCovering.N29.Lower.B16.OuterTenBook
meta import DiskCovering.N29.Lower.B16.OuterTenBook

public section

namespace DiskCovering.N29.Lower.B16.OuterTenChecks.Classification.SixteenRingCore.Outer.Book.Ten
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten (Id getWord input)
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book (checked rowSlice)

theorem checkedBlock010 :
    rowSlice (fun i : Id => checked input (getWord i) i.val) 10 = true := by native_decide

end DiskCovering.N29.Lower.B16.OuterTenChecks.Classification.SixteenRingCore.Outer.Book.Ten

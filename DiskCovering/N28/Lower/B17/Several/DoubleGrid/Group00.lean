module

public import DiskCovering.N28.Lower.B17.Several.DoubleGrid.AngleCheck
meta import DiskCovering.N28.Lower.B17.Several.DoubleGrid.AngleCheck

@[expose] public section
namespace DiskCovering.N28.Lower.B17.Several.DoubleGrid.Double

theorem checked_00 : checkBoxRange 0 2048 = true := by native_decide

theorem checked_01 : checkBoxRange 2048 2048 = true := by native_decide

theorem checked_02 : checkBoxRange 4096 2048 = true := by native_decide

theorem checked_03 : checkBoxRange 6144 2048 = true := by native_decide

end DiskCovering.N28.Lower.B17.Several.DoubleGrid.Double

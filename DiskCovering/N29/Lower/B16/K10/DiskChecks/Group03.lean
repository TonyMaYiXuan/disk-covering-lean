module

public import DiskCovering.N29.Lower.B16.K10.DiskRootFront
meta import DiskCovering.N29.Lower.B16.K10.DiskRootFront
public import DiskCovering.N29.Lower.B16.K10.DiskRootThree
meta import DiskCovering.N29.Lower.B16.K10.DiskRootThree
public import DiskCovering.N29.Lower.B16.K10.DiskPhysical
import DiskCovering.N29.Lower.B16.K10.DiskRootThree
public import DiskCovering.N29.Lower.B16.K10.DiskFirstRoot
meta import DiskCovering.N29.Lower.B16.K10.DiskFirstRoot

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.DiskChecks.Classification.SixteenRingCore.TenDisk
open DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk (firstGrandchild secondFront)

theorem secondChecked002 : secondFront 2 = true := by native_decide

theorem firstChecked001 : firstGrandchild 1 = true := by native_decide

theorem firstChecked002 : firstGrandchild 2 = true := by native_decide

theorem firstChecked003 : firstGrandchild 3 = true := by native_decide

end DiskCovering.N29.Lower.B16.K10.DiskChecks.Classification.SixteenRingCore.TenDisk

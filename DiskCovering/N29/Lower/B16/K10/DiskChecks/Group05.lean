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
open DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk (thirdFront)

theorem thirdChecked001 : thirdFront 1 = true := by native_decide

theorem thirdChecked002 : thirdFront 2 = true := by native_decide

theorem thirdChecked003 : thirdFront 3 = true := by native_decide

theorem thirdChecked004 : thirdFront 4 = true := by native_decide

end DiskCovering.N29.Lower.B16.K10.DiskChecks.Classification.SixteenRingCore.TenDisk

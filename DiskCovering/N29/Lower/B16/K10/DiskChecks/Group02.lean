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
open DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk (rootCase rootCase_of_fast secondFront)

theorem rootChecked004 : rootCase 4 = true := rootCase_of_fast 4 (by native_decide)

theorem rootChecked005 : rootCase 5 = true := rootCase_of_fast 5 (by native_decide)

theorem rootChecked006 : rootCase 6 = true := rootCase_of_fast 6 (by native_decide)

theorem secondChecked001 : secondFront 1 = true := by native_decide

end DiskCovering.N29.Lower.B16.K10.DiskChecks.Classification.SixteenRingCore.TenDisk

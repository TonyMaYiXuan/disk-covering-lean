module

public import DiskCovering.N29.Lower.B16.K10.DiskRootFront
meta import DiskCovering.N29.Lower.B16.K10.DiskRootFront
public import DiskCovering.N29.Lower.B16.K10.DiskRootThree
meta import DiskCovering.N29.Lower.B16.K10.DiskRootThree
public import DiskCovering.N29.Lower.B16.K10.DiskPhysical
import DiskCovering.N29.Lower.B16.K10.DiskRootThree
public import DiskCovering.N29.Lower.B16.K10.DiskFirstRoot
meta import DiskCovering.N29.Lower.B16.K10.DiskFirstRoot
public import DiskCovering.N29.Lower.B16.K10.DiskChecks.Group00
meta import DiskCovering.N29.Lower.B16.K10.DiskChecks.Group00

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.DiskChecks.Classification.SixteenRingCore.TenDisk
open DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk (rootCase rootCase_of_fast rootThree_of_children thirdFront)

theorem thirdChecked000 : thirdFront 0 = true := by native_decide

theorem rootChecked001 : rootCase 1 = true := rootCase_of_fast 1 (by native_decide)

theorem rootChecked002 : rootCase 2 = true := rootCase_of_fast 2 (by native_decide)

theorem rootChecked003 : rootCase 3 = true := by
  apply rootThree_of_children
  intro i
  fin_cases i
  · exact rootThreeChecked0
  · exact rootThreeChecked1
  · exact rootThreeChecked2
  · exact rootThreeChecked3
  · exact rootThreeChecked4

end DiskCovering.N29.Lower.B16.K10.DiskChecks.Classification.SixteenRingCore.TenDisk

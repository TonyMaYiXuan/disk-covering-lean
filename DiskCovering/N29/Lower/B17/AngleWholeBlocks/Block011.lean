module

public import DiskCovering.N29.Lower.B17.AngleWholeCheck
meta import DiskCovering.N29.Lower.B17.AngleWholeCheck

public section

namespace DiskCovering.N29.Lower.B17.AngleWholeBlocks.B17Unit22.ValenceBudget.AngleRate.Whole
open DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.AngleRate.Whole (chartCheck checkSlice routeCheck routes supports)

theorem checkBlock011 :
    checkSlice (supports.toList.drop 1) chartCheck 64 11 = true ∧
    checkSlice routes routeCheck 3 11 = true := by native_decide

end DiskCovering.N29.Lower.B17.AngleWholeBlocks.B17Unit22.ValenceBudget.AngleRate.Whole

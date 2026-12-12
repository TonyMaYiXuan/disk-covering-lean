module

public import DiskCovering.N29.Lower.B15.AnnularPrefix
meta import DiskCovering.N29.Lower.B15.AnnularPrefix

public section
namespace DiskCovering.N29.Lower.B15.AnnularChecks.Classification.AnnularPrice
open DiskCovering.N29.Lower.B15.Classification.AnnularPrice (paired15 prefixCheck)
open DiskCovering.N29.Lower.Classification.AnnularPrice (owners price15 turns)

set_option maxRecDepth 8192 in
theorem checkBlock000 :
    prefixCheck price15 owners owners turns 0 6 66 = true ∧
    prefixCheck paired15 owners owners turns 0 6 70 = true := by native_decide

end DiskCovering.N29.Lower.B15.AnnularChecks.Classification.AnnularPrice

namespace DiskCovering.N29.Lower.B15.AnnularChecks.Classification.AnnularPrice
open DiskCovering.N29.Lower.B15.Classification.AnnularPrice (paired15 prefixCheck)
open DiskCovering.N29.Lower.Classification.AnnularPrice (owners price15 turns)

set_option maxRecDepth 8192 in
theorem checkBlock001 :
    prefixCheck price15 owners owners turns 1 6 66 = true ∧
    prefixCheck paired15 owners owners turns 1 6 70 = true := by native_decide

end DiskCovering.N29.Lower.B15.AnnularChecks.Classification.AnnularPrice

namespace DiskCovering.N29.Lower.B15.AnnularChecks.Classification.AnnularPrice
open DiskCovering.N29.Lower.B15.Classification.AnnularPrice (paired15 prefixCheck)
open DiskCovering.N29.Lower.Classification.AnnularPrice (owners price15 turns)

set_option maxRecDepth 8192 in
theorem checkBlock002 :
    prefixCheck price15 owners owners turns 2 6 66 = true ∧
    prefixCheck paired15 owners owners turns 2 6 70 = true := by native_decide

end DiskCovering.N29.Lower.B15.AnnularChecks.Classification.AnnularPrice

namespace DiskCovering.N29.Lower.B15.AnnularChecks.Classification.AnnularPrice
open DiskCovering.N29.Lower.B15.Classification.AnnularPrice (paired15 prefixCheck)
open DiskCovering.N29.Lower.Classification.AnnularPrice (owners price15 turns)

set_option maxRecDepth 8192 in
theorem checkBlock003 :
    prefixCheck price15 owners owners turns 3 6 66 = true ∧
    prefixCheck paired15 owners owners turns 3 6 70 = true := by native_decide

end DiskCovering.N29.Lower.B15.AnnularChecks.Classification.AnnularPrice

module

public import DiskCovering.N29.Lower.B15.AnnularPrefix
meta import DiskCovering.N29.Lower.B15.AnnularPrefix

public section
namespace DiskCovering.N29.Lower.B15.AnnularChecks.Classification.AnnularPrice
open DiskCovering.N29.Lower.B15.Classification.AnnularPrice (paired15 prefixCheck)
open DiskCovering.N29.Lower.Classification.AnnularPrice (owners price15 turns)

set_option maxRecDepth 8192 in
theorem checkBlock004 :
    prefixCheck price15 owners owners turns 4 6 66 = true ∧
    prefixCheck paired15 owners owners turns 4 6 70 = true := by native_decide

end DiskCovering.N29.Lower.B15.AnnularChecks.Classification.AnnularPrice

namespace DiskCovering.N29.Lower.B15.AnnularChecks.Classification.AnnularPrice
open DiskCovering.N29.Lower.B15.Classification.AnnularPrice (paired15 prefixCheck)
open DiskCovering.N29.Lower.Classification.AnnularPrice (owners price15 turns)

set_option maxRecDepth 8192 in
theorem checkBlock005 :
    prefixCheck price15 owners owners turns 5 6 66 = true ∧
    prefixCheck paired15 owners owners turns 5 6 70 = true := by native_decide

end DiskCovering.N29.Lower.B15.AnnularChecks.Classification.AnnularPrice

namespace DiskCovering.N29.Lower.B15.AnnularChecks.Classification.AnnularPrice
open DiskCovering.N29.Lower.B15.Classification.AnnularPrice (paired15 prefixCheck)
open DiskCovering.N29.Lower.Classification.AnnularPrice (owners price15 turns)

set_option maxRecDepth 8192 in
theorem checkBlock006 :
    prefixCheck price15 owners owners turns 6 6 66 = true ∧
    prefixCheck paired15 owners owners turns 6 6 70 = true := by native_decide

end DiskCovering.N29.Lower.B15.AnnularChecks.Classification.AnnularPrice

namespace DiskCovering.N29.Lower.B15.AnnularChecks.Classification.AnnularPrice
open DiskCovering.N29.Lower.B15.Classification.AnnularPrice (paired15 prefixCheck)
open DiskCovering.N29.Lower.Classification.AnnularPrice (owners price15 turns)

set_option maxRecDepth 8192 in
theorem checkBlock007 :
    prefixCheck price15 owners owners turns 7 6 66 = true ∧
    prefixCheck paired15 owners owners turns 7 6 70 = true := by native_decide

end DiskCovering.N29.Lower.B15.AnnularChecks.Classification.AnnularPrice

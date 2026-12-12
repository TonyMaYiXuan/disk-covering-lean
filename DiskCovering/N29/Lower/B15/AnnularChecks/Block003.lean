module

public import DiskCovering.N29.Lower.B15.AnnularPrefix
meta import DiskCovering.N29.Lower.B15.AnnularPrefix

public section
namespace DiskCovering.N29.Lower.B15.AnnularChecks.Classification.AnnularPrice
open DiskCovering.N29.Lower.B15.Classification.AnnularPrice (paired15 prefixCheck)
open DiskCovering.N29.Lower.Classification.AnnularPrice (owners price15 turns)

set_option maxRecDepth 8192 in
theorem checkBlock012 :
    prefixCheck price15 owners owners turns 12 6 66 = true ∧
    prefixCheck paired15 owners owners turns 12 6 70 = true := by native_decide

end DiskCovering.N29.Lower.B15.AnnularChecks.Classification.AnnularPrice

namespace DiskCovering.N29.Lower.B15.AnnularChecks.Classification.AnnularPrice
open DiskCovering.N29.Lower.B15.Classification.AnnularPrice (paired15 prefixCheck)
open DiskCovering.N29.Lower.Classification.AnnularPrice (owners price15 turns)

set_option maxRecDepth 8192 in
theorem checkBlock013 :
    prefixCheck price15 owners owners turns 13 6 66 = true ∧
    prefixCheck paired15 owners owners turns 13 6 70 = true := by native_decide

end DiskCovering.N29.Lower.B15.AnnularChecks.Classification.AnnularPrice

namespace DiskCovering.N29.Lower.B15.AnnularChecks.Classification.AnnularPrice
open DiskCovering.N29.Lower.B15.Classification.AnnularPrice (paired15 prefixCheck)
open DiskCovering.N29.Lower.Classification.AnnularPrice (owners price15 turns)

set_option maxRecDepth 8192 in
theorem checkBlock014 :
    prefixCheck price15 owners owners turns 14 6 66 = true ∧
    prefixCheck paired15 owners owners turns 14 6 70 = true := by native_decide

end DiskCovering.N29.Lower.B15.AnnularChecks.Classification.AnnularPrice

namespace DiskCovering.N29.Lower.B15.AnnularChecks.Classification.AnnularPrice
open DiskCovering.N29.Lower.B15.Classification.AnnularPrice (paired15 prefixCheck)
open DiskCovering.N29.Lower.Classification.AnnularPrice (owners price15 turns)

set_option maxRecDepth 8192 in
theorem checkBlock015 :
    prefixCheck price15 owners owners turns 15 6 66 = true ∧
    prefixCheck paired15 owners owners turns 15 6 70 = true := by native_decide

end DiskCovering.N29.Lower.B15.AnnularChecks.Classification.AnnularPrice

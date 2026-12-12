module

public import DiskCovering.N29.Lower.B15.AnnularPrefix
meta import DiskCovering.N29.Lower.B15.AnnularPrefix

public section
namespace DiskCovering.N29.Lower.B15.AnnularChecks.Classification.AnnularPrice
open DiskCovering.N29.Lower.B15.Classification.AnnularPrice (paired15 prefixCheck)
open DiskCovering.N29.Lower.Classification.AnnularPrice (owners price15 turns)

set_option maxRecDepth 8192 in
theorem checkBlock008 :
    prefixCheck price15 owners owners turns 8 6 66 = true ∧
    prefixCheck paired15 owners owners turns 8 6 70 = true := by native_decide

end DiskCovering.N29.Lower.B15.AnnularChecks.Classification.AnnularPrice

namespace DiskCovering.N29.Lower.B15.AnnularChecks.Classification.AnnularPrice
open DiskCovering.N29.Lower.B15.Classification.AnnularPrice (paired15 prefixCheck)
open DiskCovering.N29.Lower.Classification.AnnularPrice (owners price15 turns)

set_option maxRecDepth 8192 in
theorem checkBlock009 :
    prefixCheck price15 owners owners turns 9 6 66 = true ∧
    prefixCheck paired15 owners owners turns 9 6 70 = true := by native_decide

end DiskCovering.N29.Lower.B15.AnnularChecks.Classification.AnnularPrice

namespace DiskCovering.N29.Lower.B15.AnnularChecks.Classification.AnnularPrice
open DiskCovering.N29.Lower.B15.Classification.AnnularPrice (paired15 prefixCheck)
open DiskCovering.N29.Lower.Classification.AnnularPrice (owners price15 turns)

set_option maxRecDepth 8192 in
theorem checkBlock010 :
    prefixCheck price15 owners owners turns 10 6 66 = true ∧
    prefixCheck paired15 owners owners turns 10 6 70 = true := by native_decide

end DiskCovering.N29.Lower.B15.AnnularChecks.Classification.AnnularPrice

namespace DiskCovering.N29.Lower.B15.AnnularChecks.Classification.AnnularPrice
open DiskCovering.N29.Lower.B15.Classification.AnnularPrice (paired15 prefixCheck)
open DiskCovering.N29.Lower.Classification.AnnularPrice (owners price15 turns)

set_option maxRecDepth 8192 in
theorem checkBlock011 :
    prefixCheck price15 owners owners turns 11 6 66 = true ∧
    prefixCheck paired15 owners owners turns 11 6 70 = true := by native_decide

end DiskCovering.N29.Lower.B15.AnnularChecks.Classification.AnnularPrice

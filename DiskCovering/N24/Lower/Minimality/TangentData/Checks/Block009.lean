module

public import DiskCovering.N24.Lower.Minimality.TangentData.Table
meta import DiskCovering.N24.Lower.Minimality.TangentData.Table

namespace DiskCovering.N24.Lower.Minimality.TangentData.Checks.SupportPrices
open DiskCovering.N24.Lower.Minimality.TangentData.SupportPrices (tangentBlockCheck)

public theorem tangentBlock009 : tangentBlockCheck 9 = true := by
  native_decide

end DiskCovering.N24.Lower.Minimality.TangentData.Checks.SupportPrices

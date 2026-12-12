module

public import DiskCovering.N24.Lower.Minimality.TangentData.Table
meta import DiskCovering.N24.Lower.Minimality.TangentData.Table

namespace DiskCovering.N24.Lower.Minimality.TangentData.Checks.SupportPrices
open DiskCovering.N24.Lower.Minimality.TangentData.SupportPrices (tangentBlockCheck)

public theorem tangentBlock011 : tangentBlockCheck 11 = true := by
  native_decide

end DiskCovering.N24.Lower.Minimality.TangentData.Checks.SupportPrices

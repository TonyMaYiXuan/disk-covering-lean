module

public import DiskCovering.N24.Lower.Minimality.TangentData.Table
import DiskCovering.N24.Lower.Minimality.TangentData.Checks.Block000
import DiskCovering.N24.Lower.Minimality.TangentData.Checks.Block001
import DiskCovering.N24.Lower.Minimality.TangentData.Checks.Block002
import DiskCovering.N24.Lower.Minimality.TangentData.Checks.Block003
import DiskCovering.N24.Lower.Minimality.TangentData.Checks.Block004
import DiskCovering.N24.Lower.Minimality.TangentData.Checks.Block005
import DiskCovering.N24.Lower.Minimality.TangentData.Checks.Block006
import DiskCovering.N24.Lower.Minimality.TangentData.Checks.Block007
import DiskCovering.N24.Lower.Minimality.TangentData.Checks.Block008
import DiskCovering.N24.Lower.Minimality.TangentData.Checks.Block009
import DiskCovering.N24.Lower.Minimality.TangentData.Checks.Block010
import DiskCovering.N24.Lower.Minimality.TangentData.Checks.Block011
import DiskCovering.N24.Lower.Minimality.TangentData.Checks.Block012
meta import DiskCovering.N24.Lower.Minimality.TangentData.Table
meta import DiskCovering.N24.Lower.Minimality.TangentData.Checks.Block000
meta import DiskCovering.N24.Lower.Minimality.TangentData.Checks.Block001
meta import DiskCovering.N24.Lower.Minimality.TangentData.Checks.Block002
meta import DiskCovering.N24.Lower.Minimality.TangentData.Checks.Block003
meta import DiskCovering.N24.Lower.Minimality.TangentData.Checks.Block004
meta import DiskCovering.N24.Lower.Minimality.TangentData.Checks.Block005
meta import DiskCovering.N24.Lower.Minimality.TangentData.Checks.Block006
meta import DiskCovering.N24.Lower.Minimality.TangentData.Checks.Block007
meta import DiskCovering.N24.Lower.Minimality.TangentData.Checks.Block008
meta import DiskCovering.N24.Lower.Minimality.TangentData.Checks.Block009
meta import DiskCovering.N24.Lower.Minimality.TangentData.Checks.Block010
meta import DiskCovering.N24.Lower.Minimality.TangentData.Checks.Block011
meta import DiskCovering.N24.Lower.Minimality.TangentData.Checks.Block012

namespace DiskCovering.N24.Lower.Minimality.SupportPrices
open TangentData.SupportPrices (capacityRow numericCheck price_of_check pricesCheck tangent tangentBlockCheck tangent_of_blocks)
open TangentData.Checks.SupportPrices (tangentBlock000 tangentBlock001 tangentBlock002 tangentBlock003 tangentBlock004 tangentBlock005 tangentBlock006 tangentBlock007 tangentBlock008 tangentBlock009 tangentBlock010 tangentBlock011 tangentBlock012)
open Energy.SupportCapacity

private theorem checked_block (block : Fin 13) : tangentBlockCheck block = true := by
  fin_cases block
  · exact tangentBlock000
  · exact tangentBlock001
  · exact tangentBlock002
  · exact tangentBlock003
  · exact tangentBlock004
  · exact tangentBlock005
  · exact tangentBlock006
  · exact tangentBlock007
  · exact tangentBlock008
  · exact tangentBlock009
  · exact tangentBlock010
  · exact tangentBlock011
  · exact tangentBlock012

public theorem tangent_checked (i : Fin 78) : Energy.SupportCapacity.TangentCertificate.check rQ capQ (tangent i) = true :=
  tangent_of_blocks checked_block i

private theorem checked_prices : pricesCheck = true := by native_decide

public theorem prices_checked (i : Fin 68) : numericCheck (capacityRow i) = true :=
  price_of_check checked_prices i

end DiskCovering.N24.Lower.Minimality.SupportPrices

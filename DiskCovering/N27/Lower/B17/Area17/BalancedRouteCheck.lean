module

public import DiskCovering.N27.Lower.B17.Area17.BalancedRouteData
meta import DiskCovering.N27.Lower.B17.Area17.BalancedRouteData

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.BalancedRouteCheck

open BalancedRouteData

theorem checked0 : rows0.all (Balanced.ruleCheck BalancedSources.cycles)=true := by native_decide

theorem checked1 : rows1.all (Balanced.ruleCheck BalancedSources.cycles)=true := by native_decide

end DiskCovering.N27.Classification.Area17.BalancedRouteCheck

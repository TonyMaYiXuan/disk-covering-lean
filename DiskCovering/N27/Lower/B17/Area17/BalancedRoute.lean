module

public import DiskCovering.N27.Lower.B17.Area17.BalancedRouteCheck

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.BalancedRoute

open BalancedRouteData BalancedRouteCheck

def rules := Balanced.unionRules [Balanced.rules BalancedSources.cycles rows0 checked0, Balanced.rules BalancedSources.cycles rows1 checked1]

end DiskCovering.N27.Classification.Area17.BalancedRoute

module

public import DiskCovering.N27.Lower.B17.RingArea.BalancedSources
meta import DiskCovering.N27.Lower.B17.RingArea.BalancedSources

@[expose] public section

section
namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.BalancedRouteData

def rows0 : List (Nat × List DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Balanced.Pair) := [
  (0,[(0,5)]),
  (1,[(0,6)]),
  (2,[(0,4)]),
  (3,[(3,7)]),
  (4,[(0,7),(3,5)]),
  (5,[(5,8)]),
  (6,[(4,8)]),
  (7,[(4,7)]),
  (8,[(3,6)]),
  (9,[(1,5)]),
  (10,[(1,6)]),
  (11,[(0,7),(1,4)]),
  (12,[(2,7)]),
  (13,[(2,5)]),
  (14,[(2,6)])]

def rows1 : List (Nat × List DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Balanced.Pair) := [
  (15,[(1,7),(3,5)]),
  (16,[(1,4),(5,7)]),
  (17,[(0,7),(2,4)]),
  (18,[(1,7),(2,4)]),
  (19,[(0,3),(5,7)]),
  (20,[(1,7),(4,6)]),
  (21,[(0,3),(4,6)]),
  (22,[(1,4),(1,7)]),
  (23,[(1,4),(6,8)]),
  (24,[(2,4),(6,8)]),
  (25,[(3,8)]),
  (26,[(2,8),(4,6)]),
  (27,[(0,3),(6,8)]),
  (28,[(2,8),(3,5)]),
  (29,[(2,8),(5,7)]),
  (30,[(2,8),(3,5)])]

end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.BalancedRouteData
end

section
namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.BalancedRouteCheck

open DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.BalancedRouteData

theorem checked0 : rows0.all (DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Balanced.ruleCheck DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.BalancedSources.cycles)=true := by native_decide

theorem checked1 : rows1.all (DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Balanced.ruleCheck DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.BalancedSources.cycles)=true := by native_decide

end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.BalancedRouteCheck
end

section
namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.BalancedRoute

open DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.BalancedRouteData DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.BalancedRouteCheck

def rules := DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Balanced.unionRules [DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Balanced.rules DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.BalancedSources.cycles rows0 checked0, DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Balanced.rules DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.BalancedSources.cycles rows1 checked1]

end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.BalancedRoute
end

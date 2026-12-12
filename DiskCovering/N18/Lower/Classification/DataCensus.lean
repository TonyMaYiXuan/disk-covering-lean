module

public import DiskCovering.N18.Lower.Classification.DataGraphs
public import DiskCovering.N18.Lower.Classification.DataRoutes
meta import DiskCovering.N18.Lower.Classification.DataGraphs
meta import DiskCovering.N18.Lower.Classification.DataRoutes

@[expose] public section

namespace DiskCovering.N18.Lower.Classification.Census

opaque graphs : Array RawGraph := graphs00

opaque routes : Array CensusRoute := routes00

theorem graphs_size : graphs.size = 5059 := by native_decide
theorem routes_size : routes.size = 11138 := by native_decide

def candidateIndex : Nat := 5058

def routeAt (i : Nat) : CensusRoute := routes.getD i ⟨0, [], [], false⟩

def graphAt (i : Nat) : RawGraph := graphs.getD i ⟨0, []⟩

end DiskCovering.N18.Lower.Classification.Census

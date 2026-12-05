module

public import DiskCovering.N27.Lower.B17.Area17.BalancedSourcesCheck

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.BalancedSources

open BalancedSourcesData BalancedSourcesCheck

def cycles : Array Balanced.E := (Balanced.packets cycles0 checked0 ++ Balanced.packets cycles1 checked1 ++ Balanced.packets cycles2 checked2).toArray

end DiskCovering.N27.Classification.Area17.BalancedSources

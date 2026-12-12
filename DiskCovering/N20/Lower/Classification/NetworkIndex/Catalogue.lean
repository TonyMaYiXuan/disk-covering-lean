module

public import DiskCovering.N20.Lower.Classification.NetworkIndex.Block000
public import DiskCovering.N20.Lower.Classification.NetworkIndex.Block001

@[expose] public section

namespace DiskCovering.N20.Lower.Classification.NetworkIndex

def entries : Array Nat :=
  Block000.entries ++
  Block001.entries

attribute [irreducible] entries

end DiskCovering.N20.Lower.Classification.NetworkIndex

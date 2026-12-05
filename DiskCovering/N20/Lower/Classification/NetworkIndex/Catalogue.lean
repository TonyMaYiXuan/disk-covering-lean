module

public import DiskCovering.N20.Lower.Classification.NetworkIndex.Block000
public import DiskCovering.N20.Lower.Classification.NetworkIndex.Block001
public import DiskCovering.N20.Lower.Classification.NetworkIndex.Block002
public import DiskCovering.N20.Lower.Classification.NetworkIndex.Block003
public import DiskCovering.N20.Lower.Classification.NetworkIndex.Block004
public import DiskCovering.N20.Lower.Classification.NetworkIndex.Block005
public import DiskCovering.N20.Lower.Classification.NetworkIndex.Block006
public import DiskCovering.N20.Lower.Classification.NetworkIndex.Block007
public import DiskCovering.N20.Lower.Classification.NetworkIndex.Block008
public import DiskCovering.N20.Lower.Classification.NetworkIndex.Block009
public import DiskCovering.N20.Lower.Classification.NetworkIndex.Block010
public import DiskCovering.N20.Lower.Classification.NetworkIndex.Block011
public import DiskCovering.N20.Lower.Classification.NetworkIndex.Block012
public import DiskCovering.N20.Lower.Classification.NetworkIndex.Block013
public import DiskCovering.N20.Lower.Classification.NetworkIndex.Block014
public import DiskCovering.N20.Lower.Classification.NetworkIndex.Block015
public import DiskCovering.N20.Lower.Classification.NetworkIndex.Block016
public import DiskCovering.N20.Lower.Classification.NetworkIndex.Block017
public import DiskCovering.N20.Lower.Classification.NetworkIndex.Block018
public import DiskCovering.N20.Lower.Classification.NetworkIndex.Block019
public import DiskCovering.N20.Lower.Classification.NetworkIndex.Block020
public import DiskCovering.N20.Lower.Classification.NetworkIndex.Block021
public import DiskCovering.N20.Lower.Classification.NetworkIndex.Block022

@[expose] public section

namespace DiskCovering.N20.Classification.NetworkIndex

def entries : Array Nat :=
  Block000.entries ++
  Block001.entries ++
  Block002.entries ++
  Block003.entries ++
  Block004.entries ++
  Block005.entries ++
  Block006.entries ++
  Block007.entries ++
  Block008.entries ++
  Block009.entries ++
  Block010.entries ++
  Block011.entries ++
  Block012.entries ++
  Block013.entries ++
  Block014.entries ++
  Block015.entries ++
  Block016.entries ++
  Block017.entries ++
  Block018.entries ++
  Block019.entries ++
  Block020.entries ++
  Block021.entries ++
  Block022.entries

attribute [irreducible] entries

end DiskCovering.N20.Classification.NetworkIndex

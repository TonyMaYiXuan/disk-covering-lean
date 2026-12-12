module

public import DiskCovering.N30.Lower.B15.HighDeep.NeighborWord.Block000
public import DiskCovering.N30.Lower.B15.HighDeep.NeighborWord.Block001
public import DiskCovering.N30.Lower.B15.HighDeep.NeighborWord.Block002
public import DiskCovering.N30.Lower.B15.HighDeep.NeighborWord.Block003
public import DiskCovering.N30.Lower.B15.HighDeep.NeighborWord.Block004
public import DiskCovering.N30.Lower.B15.HighDeep.NeighborWord.Block005
public import DiskCovering.N30.Lower.B15.HighDeep.NeighborWord.Block006
public import DiskCovering.N30.Lower.B15.HighDeep.NeighborWord.Block007

@[expose] public section

namespace DiskCovering.N30.Lower.B15.HighDeep.NeighborWord

def table := Exact.Certificate.IndexedBlocks.flattenCheckedLists correct
  [DiskCovering.N30.Lower.B15.HighDeep.NeighborWord.Block000.provider, DiskCovering.N30.Lower.B15.HighDeep.NeighborWord.Block001.provider, DiskCovering.N30.Lower.B15.HighDeep.NeighborWord.Block002.provider, Block003.provider, Block004.provider, Block005.provider, Block006.provider, Block007.provider]

def labels : List Label := table.val.map Receipt.label

end DiskCovering.N30.Lower.B15.HighDeep.NeighborWord

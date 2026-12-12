module

public import DiskCovering.N24.Lower.B15.Rings.Prices.Block000
public import DiskCovering.N24.Lower.B15.Rings.Prices.Block001
public import DiskCovering.N24.Lower.B15.Rings.Prices.Block002
public import DiskCovering.N24.Lower.B15.Rings.Prices.Block003
public import DiskCovering.N24.Lower.B15.Rings.Prices.Block004
public import DiskCovering.N24.Lower.B15.Rings.Prices.Block005
public import DiskCovering.N24.Lower.B15.Rings.Prices.Block006
public import DiskCovering.N24.Lower.B15.Rings.Prices.Block007
public import DiskCovering.N24.Lower.B15.Rings.Prices.Block008
public import DiskCovering.N24.Lower.B15.Rings.Prices.Block009
public import DiskCovering.N24.Lower.B15.Rings.Prices.Block010

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.Prices

def blocks : List {bs : List Batch // bs.all DiskCovering.N24.Lower.B15.Rings.Batch.check=true} := [P000.block, P001.block, P002.block, P003.block, P004.block, P005.block, P006.block, P007.block, P008.block, P009.block, P010.block]
def checked := DiskCovering.Exact.Certificate.IndexedBlocks.ofCheckedLists DiskCovering.N24.Lower.B15.Rings.Batch.check blocks
end DiskCovering.N24.Lower.B15.Rings.Prices

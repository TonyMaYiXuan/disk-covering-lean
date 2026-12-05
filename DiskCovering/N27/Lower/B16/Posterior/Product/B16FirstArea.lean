module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstArea.Block000
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstArea.Block001
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstArea.Block002
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstArea.Block003
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstArea.Block004

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstArea

open PhaseClosure.B16HighArea

def paid : Rows := join [
  DiskCovering.N27.Posterior.Product.B16FirstArea.Block000.paid,
  DiskCovering.N27.Posterior.Product.B16FirstArea.Block001.paid,
  DiskCovering.N27.Posterior.Product.B16FirstArea.Block002.paid,
  DiskCovering.N27.Posterior.Product.B16FirstArea.Block003.paid,
  DiskCovering.N27.Posterior.Product.B16FirstArea.Block004.paid
]

end DiskCovering.N27.Posterior.Product.B16FirstArea

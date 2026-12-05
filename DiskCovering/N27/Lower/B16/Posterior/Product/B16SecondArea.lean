module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondArea.Block000
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondArea.Block001
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondArea.Block002
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondArea.Block003
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondArea.Block004
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondArea.Block005
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondArea.Block006
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondArea.Block007
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondArea.Block008

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondArea

open PhaseClosure.B16HighArea

def paid : Rows := join [
  DiskCovering.N27.Posterior.Product.B16SecondArea.Block000.paid,
  DiskCovering.N27.Posterior.Product.B16SecondArea.Block001.paid,
  DiskCovering.N27.Posterior.Product.B16SecondArea.Block002.paid,
  DiskCovering.N27.Posterior.Product.B16SecondArea.Block003.paid,
  DiskCovering.N27.Posterior.Product.B16SecondArea.Block004.paid,
  DiskCovering.N27.Posterior.Product.B16SecondArea.Block005.paid,
  DiskCovering.N27.Posterior.Product.B16SecondArea.Block006.paid,
  DiskCovering.N27.Posterior.Product.B16SecondArea.Block007.paid,
  DiskCovering.N27.Posterior.Product.B16SecondArea.Block008.paid
]

end DiskCovering.N27.Posterior.Product.B16SecondArea

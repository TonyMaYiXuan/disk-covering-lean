module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondArea.Block005.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondArea.Block005.Data

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondArea.Block005

open PhaseClosure.B16HighArea

theorem valid : rows.all Choice.test = true := by native_decide

def paid : Rows := checked rows valid

end DiskCovering.N27.Posterior.Product.B16SecondArea.Block005

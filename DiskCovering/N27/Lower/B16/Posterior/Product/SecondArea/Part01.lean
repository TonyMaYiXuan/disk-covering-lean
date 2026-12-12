module

public import DiskCovering.N27.Lower.B16.Posterior.Product.SecondArea.Data.Part01
meta import DiskCovering.N27.Lower.B16.Posterior.Product.SecondArea.Data.Part01

@[expose] public section

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.SecondArea.B16SecondArea.Block008
open Data.B16SecondArea.Block008 (rows)

open PhaseClosure.B16HighArea

theorem valid : rows.all PhaseClosure.B16HighArea.Choice.test = true := by native_decide

def paid : Rows := checked rows valid

end DiskCovering.N27.Lower.B16.Posterior.Product.SecondArea.B16SecondArea.Block008
end

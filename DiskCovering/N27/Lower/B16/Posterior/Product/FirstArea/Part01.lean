module

public import DiskCovering.N27.Lower.B16.Posterior.Product.FirstArea.Data.Part01
meta import DiskCovering.N27.Lower.B16.Posterior.Product.FirstArea.Data.Part01

@[expose] public section

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.FirstArea.B16FirstArea.Block004
open Data.B16FirstArea.Block004 (rows)

open PhaseClosure.B16HighArea

theorem valid : rows.all PhaseClosure.B16HighArea.Choice.test = true := by native_decide

def paid : Rows := checked rows valid

end DiskCovering.N27.Lower.B16.Posterior.Product.FirstArea.B16FirstArea.Block004
end

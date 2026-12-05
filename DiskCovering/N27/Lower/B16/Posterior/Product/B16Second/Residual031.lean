module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Second.Residual031.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16Second.Residual031.Data
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondColumns
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondColumns

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16Second.Residual031

theorem part00Gate : gate16 B16SecondExits.fetch B16Context.secondContext B16Context.secondData
    B16SecondColumns.values part00Exits part00Keys part00Code=true := by native_decide

def part00 : Block 15 B16Context.secondContext :=
  result16 B16SecondExits.fetch B16Context.secondContext B16Context.secondData B16Context.second_binding B16SecondColumns.values part00Exits part00Keys part00Code part00Gate

def certified : Block 15 B16Context.secondContext := join [part00]

end DiskCovering.N27.Posterior.Product.B16Second.Residual031

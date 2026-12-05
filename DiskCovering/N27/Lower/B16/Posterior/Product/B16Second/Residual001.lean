module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Second.Residual001.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16Second.Residual001.Data
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondColumns
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondColumns

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16Second.Residual001

theorem part00Gate : gate16 B16SecondExits.fetch B16Context.secondContext B16Context.secondData
    B16SecondColumns.values part00Exits part00Keys part00Code=true := by native_decide

def part00 : Block 15 B16Context.secondContext :=
  result16 B16SecondExits.fetch B16Context.secondContext B16Context.secondData B16Context.second_binding B16SecondColumns.values part00Exits part00Keys part00Code part00Gate

theorem part01Gate : gate16 B16SecondExits.fetch B16Context.secondContext B16Context.secondData
    B16SecondColumns.values part01Exits part01Keys part01Code=true := by native_decide

def part01 : Block 15 B16Context.secondContext :=
  result16 B16SecondExits.fetch B16Context.secondContext B16Context.secondData B16Context.second_binding B16SecondColumns.values part01Exits part01Keys part01Code part01Gate

theorem part02Gate : gate16 B16SecondExits.fetch B16Context.secondContext B16Context.secondData
    B16SecondColumns.values part02Exits part02Keys part02Code=true := by native_decide

def part02 : Block 15 B16Context.secondContext :=
  result16 B16SecondExits.fetch B16Context.secondContext B16Context.secondData B16Context.second_binding B16SecondColumns.values part02Exits part02Keys part02Code part02Gate

theorem part03Gate : gate16 B16SecondExits.fetch B16Context.secondContext B16Context.secondData
    B16SecondColumns.values part03Exits part03Keys part03Code=true := by native_decide

def part03 : Block 15 B16Context.secondContext :=
  result16 B16SecondExits.fetch B16Context.secondContext B16Context.secondData B16Context.second_binding B16SecondColumns.values part03Exits part03Keys part03Code part03Gate

theorem part04Gate : gate16 B16SecondExits.fetch B16Context.secondContext B16Context.secondData
    B16SecondColumns.values part04Exits part04Keys part04Code=true := by native_decide

def part04 : Block 15 B16Context.secondContext :=
  result16 B16SecondExits.fetch B16Context.secondContext B16Context.secondData B16Context.second_binding B16SecondColumns.values part04Exits part04Keys part04Code part04Gate

def certified : Block 15 B16Context.secondContext := join [part00, part01, part02, part03, part04]

end DiskCovering.N27.Posterior.Product.B16Second.Residual001

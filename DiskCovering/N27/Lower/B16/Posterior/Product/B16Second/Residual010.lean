module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Second.Residual010.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16Second.Residual010.Data
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Second.ResidualCheck
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16Second.ResidualCheck
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondColumns
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondColumns

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16Second.Residual010

private def parts : List ResidualCheck.Part :=
  [⟨part00Exits, part00Keys, part00Code⟩,
    ⟨part01Exits, part01Keys, part01Code⟩,
    ⟨part02Exits, part02Keys, part02Code⟩,
    ⟨part03Exits, part03Keys, part03Code⟩,
    ⟨part04Exits, part04Keys, part04Code⟩]

private theorem checked : ResidualCheck.check B16SecondColumns.values parts = true := by native_decide

theorem part00Gate : gate16 B16SecondExits.fetch B16Context.secondContext B16Context.secondData
    B16SecondColumns.values part00Exits part00Keys part00Code=true :=
  ResidualCheck.partGate checked ⟨0, by decide⟩

def part00 : Block 15 B16Context.secondContext :=
  result16 B16SecondExits.fetch B16Context.secondContext B16Context.secondData B16Context.second_binding B16SecondColumns.values part00Exits part00Keys part00Code part00Gate

theorem part01Gate : gate16 B16SecondExits.fetch B16Context.secondContext B16Context.secondData
    B16SecondColumns.values part01Exits part01Keys part01Code=true :=
  ResidualCheck.partGate checked ⟨1, by decide⟩

def part01 : Block 15 B16Context.secondContext :=
  result16 B16SecondExits.fetch B16Context.secondContext B16Context.secondData B16Context.second_binding B16SecondColumns.values part01Exits part01Keys part01Code part01Gate

theorem part02Gate : gate16 B16SecondExits.fetch B16Context.secondContext B16Context.secondData
    B16SecondColumns.values part02Exits part02Keys part02Code=true :=
  ResidualCheck.partGate checked ⟨2, by decide⟩

def part02 : Block 15 B16Context.secondContext :=
  result16 B16SecondExits.fetch B16Context.secondContext B16Context.secondData B16Context.second_binding B16SecondColumns.values part02Exits part02Keys part02Code part02Gate

theorem part03Gate : gate16 B16SecondExits.fetch B16Context.secondContext B16Context.secondData
    B16SecondColumns.values part03Exits part03Keys part03Code=true :=
  ResidualCheck.partGate checked ⟨3, by decide⟩

def part03 : Block 15 B16Context.secondContext :=
  result16 B16SecondExits.fetch B16Context.secondContext B16Context.secondData B16Context.second_binding B16SecondColumns.values part03Exits part03Keys part03Code part03Gate

theorem part04Gate : gate16 B16SecondExits.fetch B16Context.secondContext B16Context.secondData
    B16SecondColumns.values part04Exits part04Keys part04Code=true :=
  ResidualCheck.partGate checked ⟨4, by decide⟩

def part04 : Block 15 B16Context.secondContext :=
  result16 B16SecondExits.fetch B16Context.secondContext B16Context.secondData B16Context.second_binding B16SecondColumns.values part04Exits part04Keys part04Code part04Gate

def certified : Block 15 B16Context.secondContext := join [part00, part01, part02, part03, part04]

end DiskCovering.N27.Posterior.Product.B16Second.Residual010

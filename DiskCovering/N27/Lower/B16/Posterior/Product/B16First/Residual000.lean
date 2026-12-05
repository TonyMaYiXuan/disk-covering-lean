module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16First.Residual000.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16First.Residual000.Data
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstColumns
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstColumns

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16First.Residual000

@[no_expose] def parts : List B16FirstExits.ResidualPart :=
  [⟨part00Exits, part00Keys, part00Code⟩,
   ⟨part01Exits, part01Keys, part01Code⟩,
   ⟨part02Exits, part02Keys, part02Code⟩,
   ⟨part03Exits, part03Keys, part03Code⟩,
   ⟨part04Exits, part04Keys, part04Code⟩]

private theorem checks : B16FirstExits.checkResidual B16FirstColumns.values parts = true := by
  native_decide

private theorem partGate (i : Fin parts.length) :
    gate16 B16FirstExits.fetch B16Context.firstContext B16Context.firstData
      B16FirstColumns.values parts[i.val].exits parts[i.val].keys parts[i.val].code = true := by
  have h := checks
  rw [B16FirstExits.checkResidual_eq] at h
  exact List.all_eq_true.mp h _ (List.getElem_mem i.isLt)

theorem part00Gate : gate16 B16FirstExits.fetch B16Context.firstContext B16Context.firstData
    B16FirstColumns.values part00Exits part00Keys part00Code=true :=
  partGate ⟨0, by decide⟩

def part00 : Block 15 B16Context.firstContext :=
  result16 B16FirstExits.fetch B16Context.firstContext B16Context.firstData B16Context.first_binding B16FirstColumns.values part00Exits part00Keys part00Code part00Gate

theorem part01Gate : gate16 B16FirstExits.fetch B16Context.firstContext B16Context.firstData
    B16FirstColumns.values part01Exits part01Keys part01Code=true :=
  partGate ⟨1, by decide⟩

def part01 : Block 15 B16Context.firstContext :=
  result16 B16FirstExits.fetch B16Context.firstContext B16Context.firstData B16Context.first_binding B16FirstColumns.values part01Exits part01Keys part01Code part01Gate

theorem part02Gate : gate16 B16FirstExits.fetch B16Context.firstContext B16Context.firstData
    B16FirstColumns.values part02Exits part02Keys part02Code=true :=
  partGate ⟨2, by decide⟩

def part02 : Block 15 B16Context.firstContext :=
  result16 B16FirstExits.fetch B16Context.firstContext B16Context.firstData B16Context.first_binding B16FirstColumns.values part02Exits part02Keys part02Code part02Gate

theorem part03Gate : gate16 B16FirstExits.fetch B16Context.firstContext B16Context.firstData
    B16FirstColumns.values part03Exits part03Keys part03Code=true :=
  partGate ⟨3, by decide⟩

def part03 : Block 15 B16Context.firstContext :=
  result16 B16FirstExits.fetch B16Context.firstContext B16Context.firstData B16Context.first_binding B16FirstColumns.values part03Exits part03Keys part03Code part03Gate

theorem part04Gate : gate16 B16FirstExits.fetch B16Context.firstContext B16Context.firstData
    B16FirstColumns.values part04Exits part04Keys part04Code=true :=
  partGate ⟨4, by decide⟩

def part04 : Block 15 B16Context.firstContext :=
  result16 B16FirstExits.fetch B16Context.firstContext B16Context.firstData B16Context.first_binding B16FirstColumns.values part04Exits part04Keys part04Code part04Gate

def certified : Block 15 B16Context.firstContext := join [part00, part01, part02, part03, part04]

end DiskCovering.N27.Posterior.Product.B16First.Residual000

module

public import DiskCovering.N27.Lower.B17.Posterior.Product.Bundle01
meta import DiskCovering.N27.Lower.B17.Posterior.Product.Bundle01

@[expose] public section

namespace DiskCovering.N27.Lower.B17.PhaseClosure.B17PrefixMaps
open DiskCovering.N27.Lower.B17.PhaseClosure.B17PrefixMapFamily Posterior.Product

theorem packets_size : DiskCovering.N27.Lower.B17.PhaseClosure.B17PrefixMapsData.packets.size=1155 := by native_decide
theorem rows_size : DiskCovering.N27.Lower.B17.PhaseClosure.B17PrefixMapsData.rows.size=3311 := Posterior.Product.PhaseClosure.B17PrefixMapsData.original_count
abbrev sources := Posterior.Product.MapInputs.sources
abbrev row := Posterior.Product.MapInputs.prefixRow

theorem each_checked (i : Fin 3311) : (row i).check sources = true :=
  Posterior.Product.MapInputs.prefixChecked _ (Posterior.Product.MapPackets.each (row i).source) (Posterior.Product.MapPrefix.each i)

theorem checked : DiskCovering.N27.Lower.B17.PhaseClosure.B17PrefixMapFamily.check sources row = true :=
  List.all_eq_true.mpr fun i _ => each_checked i

end DiskCovering.N27.Lower.B17.PhaseClosure.B17PrefixMaps

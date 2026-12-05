module

public import DiskCovering.N27.Lower.B17.Posterior.Product.MapPackets
meta import DiskCovering.N27.Lower.B17.Posterior.Product.MapPackets
public import DiskCovering.N27.Lower.B17.Posterior.Product.MapPrefix
meta import DiskCovering.N27.Lower.B17.Posterior.Product.MapPrefix

@[expose] public section

namespace DiskCovering.N27.PhaseClosure.B17PrefixMaps
open B17PrefixMapFamily Posterior.Product

theorem packets_size : B17PrefixMapsData.packets.size=1155 := by native_decide
theorem rows_size : B17PrefixMapsData.rows.size=3311 := B17PrefixMapsData.original_count
abbrev sources := MapInputs.sources
abbrev row := MapInputs.prefixRow

theorem each_checked (i : Fin 3311) : (row i).check sources = true :=
  MapInputs.prefixChecked _ (MapPackets.each (row i).source) (MapPrefix.each i)

theorem checked : B17PrefixMapFamily.check sources row = true :=
  List.all_eq_true.mpr fun i _ => each_checked i

end DiskCovering.N27.PhaseClosure.B17PrefixMaps

module

public import DiskCovering.N27.Lower.B17.PhaseClosure.Bundle00
meta import DiskCovering.N27.Lower.B17.PhaseClosure.Bundle00

@[expose] public section

namespace DiskCovering.N27.Lower.B17.Posterior.Product.PhaseClosure.B17PrefixMapsData
open DiskCovering.N27.Lower.B17.PhaseClosure.B17PrefixMapsData (decoded rows)

theorem decoded_complete : decoded = some rows := Residual.PhaseClosure.CompactSourcesCodec.some_getD decoded #[] (by native_decide)
theorem original_count : rows.size = 3311 := by native_decide

end DiskCovering.N27.Lower.B17.Posterior.Product.PhaseClosure.B17PrefixMapsData

namespace DiskCovering.N27.Lower.B17.Posterior.Product.PhaseClosure.B17CompactSuffixData
open DiskCovering.N27.Lower.B17.PhaseClosure.B17CompactSuffixData (decoded rows)

theorem decoded_complete : decoded=some rows := Residual.PhaseClosure.CompactSourcesCodec.some_getD decoded #[] (by native_decide)
theorem count : rows.size=2253 := by native_decide

end DiskCovering.N27.Lower.B17.Posterior.Product.PhaseClosure.B17CompactSuffixData

namespace DiskCovering.N27.Lower.B17.Posterior.Product.PhaseClosure.B17CompactWheelMapsData
open DiskCovering.N27.Lower.B17.PhaseClosure.B17CompactWheelMapsData (decoded rows)

theorem decoded_complete : decoded=some rows := Residual.PhaseClosure.CompactSourcesCodec.some_getD decoded #[] (by native_decide)
theorem count : rows.size=12 := by native_decide

end DiskCovering.N27.Lower.B17.Posterior.Product.PhaseClosure.B17CompactWheelMapsData

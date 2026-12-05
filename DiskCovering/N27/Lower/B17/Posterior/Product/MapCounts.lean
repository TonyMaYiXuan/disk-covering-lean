module

public import DiskCovering.N27.Lower.B17.PhaseClosure.B17PrefixMapsData
meta import DiskCovering.N27.Lower.B17.PhaseClosure.B17PrefixMapsData
public import DiskCovering.N27.Lower.B17.PhaseClosure.B17CompactSuffixData
meta import DiskCovering.N27.Lower.B17.PhaseClosure.B17CompactSuffixData
public import DiskCovering.N27.Lower.B17.PhaseClosure.B17CompactWheelMapsData
meta import DiskCovering.N27.Lower.B17.PhaseClosure.B17CompactWheelMapsData

@[expose] public section

namespace DiskCovering.N27.PhaseClosure.B17PrefixMapsData

theorem decoded_complete : decoded = some rows := CompactSourcesCodec.some_getD decoded #[] (by native_decide)
theorem original_count : rows.size = 3311 := by native_decide

end DiskCovering.N27.PhaseClosure.B17PrefixMapsData

namespace DiskCovering.N27.PhaseClosure.B17CompactSuffixData

theorem decoded_complete : decoded=some rows := CompactSourcesCodec.some_getD decoded #[] (by native_decide)
theorem count : rows.size=2253 := by native_decide

end DiskCovering.N27.PhaseClosure.B17CompactSuffixData

namespace DiskCovering.N27.PhaseClosure.B17CompactWheelMapsData

theorem decoded_complete : decoded=some rows := CompactSourcesCodec.some_getD decoded #[] (by native_decide)
theorem count : rows.size=12 := by native_decide

end DiskCovering.N27.PhaseClosure.B17CompactWheelMapsData

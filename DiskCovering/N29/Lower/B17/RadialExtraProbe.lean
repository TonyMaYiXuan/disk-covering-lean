module

public import DiskCovering.N29.Lower.B17.RadialExtra
meta import DiskCovering.N29.Lower.B17.RadialExtra

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.RadialExtra
open DiskCovering.N29.Lower.B17.B17Unit22.RadialExtra.Box

theorem sample_checked : leaf ⟨sample.1,sample.2.1⟩ ⟨sample.2.2.1,sample.2.2.2⟩=true := by native_decide
theorem strict_cost : cycleCost+cap<0 := by norm_num [cycleCost,cap]

end DiskCovering.N29.Lower.B17.B17Unit22.RadialExtra

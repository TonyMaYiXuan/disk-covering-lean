module

public import DiskCovering.N29.Lower.B17.AngleExtremaData
meta import DiskCovering.N29.Lower.B17.AngleExtremaData

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.AngleRate.Extrema
open Geometry.Basic (length)
def sample : Both := poles.head!
theorem representative : poles.length=2 ∧ sample.pack.delta= -9/25 ∧ sample.pack.bankOK=true ∧
    sample.row false 19=true ∧ sample.row true 19=true := by native_decide
end DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.AngleRate.Extrema

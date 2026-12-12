module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Data.Case26
meta import DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Data.Case26

@[expose] public section

/-! Generated exact positive-basis gates. These source proofs are to be
elaborated by the fixed local Lean compiler. -/

namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Checks.Case26
open Data.Case26 (farCover farEndpoint nearCover shallowHi shallowLo)

open DiskCovering.N23.Lower.Exact.PositiveBasisRootCover DiskCovering.N23.Lower.Residual.R1.FiveRootPeakSource

theorem near_cover_checked :
    checkFrom (nearPolynomial shallowHi) (shallowHi + 2)
      lowerEndpoint nearCover = true := by native_decide

theorem far_cover_checked :
    checkFrom (farPolynomial shallowLo) farEndpoint
      lowerEndpoint farCover = true := by native_decide

theorem near_cover_nonempty : nearCover ≠ [] := by native_decide
theorem far_cover_nonempty : farCover ≠ [] := by native_decide

end DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Checks.Case26

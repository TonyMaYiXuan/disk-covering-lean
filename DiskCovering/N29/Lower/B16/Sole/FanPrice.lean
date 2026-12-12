module

public import DiskCovering.N29.Lower.B15.ClusterPayment
meta import DiskCovering.N29.Lower.B15.ClusterPayment

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Fan
open B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
def seam : ℚ := 847/1000
theorem shellChecks : ∀ b : Bool,run b (9/20) seam ⟨0,11/7⟩ 20=true := by native_decide
def tariff : Tariff where
  rate := 9/20
  unit := seam
  nonnegative := by norm_num
  upper b _ lo hi := run_sound 20 ⟨by simpa using lo,by push_cast;linarith only [hi,Real.pi_lt_d6]⟩ lo hi (shellChecks b)
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Fan

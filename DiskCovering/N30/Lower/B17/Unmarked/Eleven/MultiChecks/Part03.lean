module

public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.MultiChecks.Common
meta import DiskCovering.N30.Lower.B17.Unmarked.Eleven.MultiChecks.Common

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Eleven.MultiChecks.ZeroElevenMultiS3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem shard : ∀ i : Fin 166, DiskCovering.N30.Lower.B17.Unmarked.Eleven.MultiChecks.ZeroElevenMultiFast.scanFast ⟨498 + i.val, by omega⟩ = true := by native_decide

end DiskCovering.N30.Lower.B17.Unmarked.Eleven.MultiChecks.ZeroElevenMultiS3

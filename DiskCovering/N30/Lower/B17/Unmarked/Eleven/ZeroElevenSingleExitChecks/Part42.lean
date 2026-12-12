module

public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenSingleExitChecks.Common
meta import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenSingleExitChecks.Common

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenSingleExitChecks.Part42
open DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenSingleExitChecks.Common

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem shard : singleSlice ⟨646, by decide⟩ 5850 6000 = true := by native_decide

end DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenSingleExitChecks.Part42

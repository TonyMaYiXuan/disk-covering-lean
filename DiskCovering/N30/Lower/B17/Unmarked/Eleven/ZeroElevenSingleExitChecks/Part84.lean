module

public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenSingleExitChecks.Common
meta import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenSingleExitChecks.Common

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenSingleExitChecks.Part84
open DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenSingleExitChecks.Common
open DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase
open DiskCovering.N30.Lower.B17.Unmarked.ZeroRestoredRows

def singleActiveModels : List Nat := [638, 643, 644, 646, 647, 656, 658, 660]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem shard : ∀ m : Fin 664,
    (decide (m.val ∈ singleActiveModels) || singleFor m) = true := by
  native_decide

set_option maxHeartbeats 0 in
theorem taxes : ∀ m : Fin 664,
    0 ≤ (fee m).1 ∧ (tick (fee m).2 : ℚ) / 10000 ≤ (fee m).2 := by
  native_decide

end DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenSingleExitChecks.Part84

module

public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenExitChecks.Common
meta import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenExitChecks.Common

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenExitChecks.Part76
open DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenExitChecks.Common

def models : List Nat := [225, 232, 234, 241, 242]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem check : models.all (fun k => if h : k < 664 then middleFor ⟨k, h⟩ else true) = true := by
  native_decide

theorem shard (m : Fin 664) (hm : m.val ∈ models) : middleFor m = true := by
  have hc := List.all_eq_true.mp check m.val hm
  simpa [m.isLt] using hc

end DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenExitChecks.Part76

module

public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast
meta import DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part22

def models : List Nat := [441, 442, 443, 446, 447, 448, 450, 452, 454]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem check : models.all (fun k =>
    if h : k < 664 then MarkedPreparedFast.closedModelFast ⟨k, h⟩ MarkedPreparedFast.buckets11 else true) = true := by
  native_decide

theorem shard (m : Fin 664) (hm : m.val ∈ models) :
    MarkedPreparedFast.modelOk m := by
  have hc := List.all_eq_true.mp check m.val hm
  simp only [m.isLt, ↓reduceDIte] at hc
  have hfin : (⟨m.val, m.isLt⟩ : Fin 664) = m := Fin.ext rfl
  rw [hfin] at hc
  exact MarkedPreparedFast.closedModelFast_sound m hc

end DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part22

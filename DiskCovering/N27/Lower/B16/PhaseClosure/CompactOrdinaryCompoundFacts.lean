module

public import DiskCovering.N27.Lower.B16.PhaseClosure.CompactOrdinaryCompoundChecks
public import DiskCovering.N27.Lower.Residual.PhaseBatchReplay.Sound
public import DiskCovering.N27.Lower.Residual.PhaseCyclicBounds

@[expose] public section

namespace DiskCovering.N27.PhaseClosure.CompactOrdinaryCompoundData

open Residual

theorem checked (i : Fin 4) : (packed i).check (upperRadiusQ^2) = true :=
  (PhaseBatchReplay.check_eq (packed i) (upperRadiusQ^2) SourcePathDomain.Cyclic.check_sixteen).symm.trans
    (replayed i)

theorem transport_checked : (packed 0).transport.check = true := by
  have h := checked 0
  simp only [PhaseBatch.Packed.check,PhaseBatch.Packed.localCheck,Bool.and_eq_true_iff] at h
  exact h.2.1.1.2

end DiskCovering.N27.PhaseClosure.CompactOrdinaryCompoundData

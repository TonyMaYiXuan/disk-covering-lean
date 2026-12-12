module

public import DiskCovering.N16.Lower.Candidate.QuinticModeApproxIndexed
meta import DiskCovering.N16.Lower.Candidate.QuinticModeApproxIndexed

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace DiskCovering.N16.Lower.Candidate.QuinticModeIndexBinding

open DiskCovering.N16.Root

open Exact.Matrix.FiniteMatrixCertificate
open DiskCovering.N16.Lower.Candidate.QuinticData
open DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast

abbrev ModeIndex := Fin 2278

/-! The sorted frequency-key table is an implementation of the same mode
    enumeration used by `modes`.  This small finite gate is the inverse half
    of the already checked `modeIndexOf` range/match gates. -/
def modeIndexBindingCheck : Bool :=
  allFin (fun m : ModeIndex =>
    decide (modeIndexOf (modes m).frequency = m.val))

theorem modeIndexBindingCheck_true : modeIndexBindingCheck = true := by
  native_decide

theorem mode_index_of_mode (m : ModeIndex) :
    modeIndexOf (modes m).frequency = m.val := by
  exact (allFin_eq_true_iff (P := fun m : ModeIndex =>
    modeIndexOf (modes m).frequency = m.val)).mp (by
      simpa [modeIndexBindingCheck] using modeIndexBindingCheck_true) m

end DiskCovering.N16.Lower.Candidate.QuinticModeIndexBinding

module

public import DiskCovering.N16.Lower.Candidate.IntegerCertificate

@[expose] public section

namespace DiskCovering.N16
namespace Candidate.IntegerSummaryBinding

open Candidate.IntegerCertificate
open Candidate.IntegerSummaryInput

/-! Exact binding for the compact inverse-residual summary.

The runtime checker uses the row `L1` values, while the theorem below keeps
the expanded residual table as the mathematical meaning of those values.
-/

set_option maxHeartbeats 0 in
theorem inverse_row_l1_binding :
    ∀ i : Fin 26,
      inverseRowL1 i =
        ∑ j, Int.natAbs (inverseResidual i j) := by
  intro i
  fin_cases i <;> decide +kernel


end Candidate.IntegerSummaryBinding
end DiskCovering.N16

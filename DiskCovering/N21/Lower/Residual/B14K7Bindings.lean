module

public import DiskCovering.N21.Lower.Residual.B14K7Transport
meta import DiskCovering.N21.Lower.Residual.B14K7Transport

@[expose] public section

/-! Actual input identities, independent of the role-network elimination
blocks. The final network assembly consumes these same checked bindings. -/
namespace DiskCovering.N21.Lower.Residual.B14K7Network
open DiskCovering.N21.Lower.Residual.B14K7Data B14RoleChecks.B14K7Data

set_option maxHeartbeats 0 in
theorem payload_checked : payloadCheck = true := by native_decide

set_option maxHeartbeats 0 in
/-- Every original rod label and numerator, including zero-step owner
merges, is bound to its role source without evaluating an energy matrix. -/
theorem bindings : ∀ (j : Fin 19800) (k : Fin 50),
    (physicalVertex j (roleRods (responseIndex j) k).1,
     physicalVertex j (roleRods (responseIndex j) k).2) = rods j k ∧
    roleNumerator (responseIndex j) k = numerator j k := by native_decide

theorem weights_binding (j : Fin 19800) (k : Fin 50) :
    roleWeights (responseIndex j) k = weights j k :=
  congrFun (weights_eq_of_numerators j (funext (fun l => (bindings j l).2))) k

end DiskCovering.N21.Lower.Residual.B14K7Network

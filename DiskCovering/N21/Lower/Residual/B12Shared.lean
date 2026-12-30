module

public import DiskCovering.N21.Lower.Residual.B12InputChecks
meta import DiskCovering.N21.Lower.Residual.B12InputChecks
public import DiskCovering.N21.Lower.Residual.B12Exclusion.Network.Block000
meta import DiskCovering.N21.Lower.Residual.B12Exclusion.Network.Block000
public import DiskCovering.N21.Lower.Residual.B12Exclusion.Network.Block001
meta import DiskCovering.N21.Lower.Residual.B12Exclusion.Network.Block001
public import DiskCovering.N21.Lower.Residual.B12Exclusion.Network.Block002
meta import DiskCovering.N21.Lower.Residual.B12Exclusion.Network.Block002
public import DiskCovering.N21.Lower.Residual.B12Exclusion.Network.Block003
meta import DiskCovering.N21.Lower.Residual.B12Exclusion.Network.Block003
public import DiskCovering.N21.Lower.Residual.B12Exclusion.Network.Block004
meta import DiskCovering.N21.Lower.Residual.B12Exclusion.Network.Block004

@[expose] public section

/-! The five role networks and the one whole-angle Taylor domain are
accepted independently of the 38 response-dependent matrix gates. -/
namespace DiskCovering.N21.Lower.Residual.B12Shared

open DiskCovering.N21.Lower.Residual.B12Data

theorem role_network_check (s : Fin 5) : DiskCovering.N21.Lower.Residual.Network.check (roleCertificate s) = true := by
  fin_cases s
  · exact B12Exclusion.Network.network0_checked
  · exact B12Exclusion.Network.network1_checked
  · exact B12Exclusion.Network.network2_checked
  · exact B12Exclusion.Network.network3_checked
  · exact B12Exclusion.Network.network4_checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_check : DiskCovering.N21.Lower.Residual.AngleEnergy.checkShape (angles 0) = true := by native_decide

private theorem checkShape_with_weights {n a e : ℕ} (d : DiskCovering.N21.Lower.Residual.AngleEnergy.Data n a e)
    (w : Fin e → ℚ) :
    DiskCovering.N21.Lower.Residual.AngleEnergy.checkShape { d with weights := w } = DiskCovering.N21.Lower.Residual.AngleEnergy.checkShape d := by
  cases d
  rfl

theorem shape_check_all (j : Fin 38) : DiskCovering.N21.Lower.Residual.AngleEnergy.checkShape (angles j) = true := by
  have hdata : angles j = { angles 0 with weights := response j } := rfl
  exact (congrArg DiskCovering.N21.Lower.Residual.AngleEnergy.checkShape hdata).trans
    ((checkShape_with_weights (angles 0) _).trans shape_check)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pairs_spec : (∀ k : Fin 66, (pairs k).1 < (pairs k).2) ∧
    (∀ i j : Fin 12, i < j → ∃! k : Fin 66, pairs k = (i,j)) := by
  change (∀ k : Fin 66, (pairs k).1 < (pairs k).2) ∧
    (∀ i j : Fin 12, i < j →
      ∃ k : Fin 66, pairs k = (i,j) ∧ ∀ l : Fin 66, pairs l = (i,j) → l = k)
  native_decide

end DiskCovering.N21.Lower.Residual.B12Shared

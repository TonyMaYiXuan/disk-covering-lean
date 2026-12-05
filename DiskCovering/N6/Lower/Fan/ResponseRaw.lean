module

public import DiskCovering.N6.Lower.Fan.ResponseMatrix

@[expose] public section

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace DiskCovering.N6.Lower.Fan.Response
open scoped BigOperators Matrix
noncomputable section

def T : Matrix Free Anchor ℝ := ResponseCircuit.T exactRoot

theorem T_bounds (i : Free) (j : Anchor) :
    Interval.Contains (ResponseCircuit.TBox i j) (T i j) :=
  ResponseCircuit.T_bound exactRoot exactRoot_mem i j

theorem raw_matrix_balance :
    DirichletResponse.freeLaplacian edges Stress.rawWeight * T +
      DirichletResponse.boundaryBlock edges Stress.rawWeight = 0 := by
  have ha : HarmonicData.da (parameters exactRoot) ≠ 0 := by
    rw [← da_binding exactRoot]
    exact (ResponseCircuit.da_pos exactRoot exactRoot_mem).ne'
  have hb : HarmonicData.db (parameters exactRoot) ≠ 0 := by
    rw [← db_binding exactRoot]
    exact (ResponseCircuit.db_pos exactRoot exactRoot_mem).ne'
  have hc : HarmonicData.dc (parameters exactRoot) ≠ 0 := by
    rw [← dc_binding exactRoot]
    exact (ResponseCircuit.dc_pos exactRoot exactRoot_mem).ne'
  have hd : HarmonicData.denominator (parameters exactRoot) ≠ 0 := by
    rw [← den_binding exactRoot]
    exact (ResponseCircuit.den_pos exactRoot exactRoot_mem).ne'
  have hw : HarmonicData.rawWeight (parameters exactRoot) = Stress.rawWeight := by rfl
  have hT : HarmonicData.matrix (parameters exactRoot) = T := by
    exact (T_binding exactRoot).symm
  have h := HarmonicData.matrix_equation (parameters exactRoot) ha hb hc hd
  rw [hw, hT] at h
  exact h

end
end DiskCovering.N6.Lower.Fan.Response

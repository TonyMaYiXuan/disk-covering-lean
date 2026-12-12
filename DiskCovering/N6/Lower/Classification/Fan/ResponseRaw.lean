module

public import DiskCovering.N6.Lower.Classification.Fan.ResponseMatrix

@[expose] public section

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace DiskCovering.N6.Lower.Classification.Fan.Response
open Root (exactRoot exactRoot_mem)
open scoped BigOperators Matrix
noncomputable section

def T : Matrix Free Anchor ℝ := DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.T exactRoot

theorem T_bounds (i : Free) (j : Anchor) :
    Exact.Interval.Contains (DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.TBox i j) (T i j) :=
  DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.T_bound exactRoot exactRoot_mem i j

theorem raw_matrix_balance :
    Energy.Harmonic.DirichletResponse.freeLaplacian edges DiskCovering.N6.Lower.Classification.Fan.Stress.rawWeight * T +
      Energy.Harmonic.DirichletResponse.boundaryBlock edges DiskCovering.N6.Lower.Classification.Fan.Stress.rawWeight = 0 := by
  have ha : DiskCovering.N6.Lower.Classification.Fan.HarmonicData.da (parameters exactRoot) ≠ 0 := by
    rw [← da_binding exactRoot]
    exact (DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.da_pos exactRoot exactRoot_mem).ne'
  have hb : DiskCovering.N6.Lower.Classification.Fan.HarmonicData.db (parameters exactRoot) ≠ 0 := by
    rw [← db_binding exactRoot]
    exact (DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.db_pos exactRoot exactRoot_mem).ne'
  have hc : DiskCovering.N6.Lower.Classification.Fan.HarmonicData.dc (parameters exactRoot) ≠ 0 := by
    rw [← dc_binding exactRoot]
    exact (DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.dc_pos exactRoot exactRoot_mem).ne'
  have hd : DiskCovering.N6.Lower.Classification.Fan.HarmonicData.denominator (parameters exactRoot) ≠ 0 := by
    rw [← den_binding exactRoot]
    exact (DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.den_pos exactRoot exactRoot_mem).ne'
  have hw : DiskCovering.N6.Lower.Classification.Fan.HarmonicData.rawWeight (parameters exactRoot) = DiskCovering.N6.Lower.Classification.Fan.Stress.rawWeight := by rfl
  have hT : DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters exactRoot) = T := by
    exact (T_binding exactRoot).symm
  have h := DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix_equation (parameters exactRoot) ha hb hc hd
  rw [hw, hT] at h
  exact h

end
end DiskCovering.N6.Lower.Classification.Fan.Response

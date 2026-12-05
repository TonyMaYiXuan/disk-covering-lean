module

public import DiskCovering.N6.Lower.Fan.ResponseRaw
public import DiskCovering.N6.Lower.Energy.DirichletResponseScaling

@[expose] public section

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace DiskCovering.N6.Lower.Fan.Response
open scoped BigOperators Matrix
noncomputable section

theorem matrix_balance :
    DirichletResponse.freeLaplacian edges Stress.weight * T +
      DirichletResponse.boundaryBlock edges Stress.weight = 0 := by
  exact DirichletResponse.normalize_matrix_balance (a := 6) (f := 8)
    edges Stress.rawWeight T Stress.total raw_matrix_balance

/-- Every angle vector gets one harmonic realization of the original graph. -/
theorem harmonic_balance (θ : Anchor → ℝ) (i : Free) :
    divergence (fun e => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges Stress.weight (DirichletResponse.realization T θ))
      (Fin.natAdd 6 i) = (0,0) :=
  DirichletResponse.response_balance (a := 6) (f := 8)
    edges Stress.weight T matrix_balance θ i

end
end DiskCovering.N6.Lower.Fan.Response

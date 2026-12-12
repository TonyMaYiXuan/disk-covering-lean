module

public import DiskCovering.N6.Lower.Classification.Fan.ResponseRaw
public import DiskCovering.N6.Lower.Energy.DirichletResponseScaling

@[expose] public section

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace DiskCovering.N6.Lower.Classification.Fan.Response
open Root (a)
open DiskCovering.Energy.Graph (divergence weightedForce)
open scoped BigOperators Matrix
noncomputable section

theorem matrix_balance :
    DiskCovering.Energy.Harmonic.DirichletResponse.freeLaplacian edges DiskCovering.N6.Lower.Classification.Fan.Stress.weight * T +
      DiskCovering.Energy.Harmonic.DirichletResponse.boundaryBlock edges DiskCovering.N6.Lower.Classification.Fan.Stress.weight = 0 := by
  exact DiskCovering.N6.Lower.Energy.DirichletResponse.normalize_matrix_balance (a := 6) (f := 8)
    edges DiskCovering.N6.Lower.Classification.Fan.Stress.rawWeight T DiskCovering.N6.Lower.Classification.Fan.Stress.total raw_matrix_balance

/-- Every angle vector gets one harmonic realization of the original graph. -/
theorem harmonic_balance (θ : Anchor → ℝ) (i : Free) :
    divergence (fun e => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges DiskCovering.N6.Lower.Classification.Fan.Stress.weight (DiskCovering.Energy.Harmonic.DirichletResponse.realization T θ))
      (Fin.natAdd 6 i) = (0,0) :=
  DiskCovering.Energy.Harmonic.DirichletResponse.response_balance (a := 6) (f := 8)
    edges DiskCovering.N6.Lower.Classification.Fan.Stress.weight T matrix_balance θ i

end
end DiskCovering.N6.Lower.Classification.Fan.Response

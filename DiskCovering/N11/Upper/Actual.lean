module

public import DiskCovering.N11.Root.Completion
public import DiskCovering.N11.Upper.Certificate
public import DiskCovering.N11.Upper.MeshCover

@[expose] public section

namespace DiskCovering.N11.Upper
open Root (candidateParameters)

/-- Once the actual scalar closure has been proved, the old upper-bound
certificate is a harmless equivalent wrapper.  These constant witnesses do
not replace the proof of `hG`; that proof comes from the actual norm trace. -/
private theorem closureCertificate_of_zero {G : ℝ} (hG : G = 0) :
    Lower.Exact.QuadraticNorm.ClosureCertificate G := by
  refine ⟨-1, 1, 1, 1, 1, ?_⟩
  norm_num [hG]

private theorem exactUpper_of_scalar_closure
    (hG : candidateParameters.closure = 0) : ExactUpperFacts :=
  UpperCertificate11.actualExactUpperFacts_of_closure
    Root.RootCertificate11.actual Root.RootCertificate11.actual_check
    (closureCertificate_of_zero hG)

theorem actual_cover : covers 11 centers radius :=
  centers_cover_of_exact_facts (exactUpper_of_scalar_closure Root.ProofTasks.rootGoal.1)

end DiskCovering.N11.Upper

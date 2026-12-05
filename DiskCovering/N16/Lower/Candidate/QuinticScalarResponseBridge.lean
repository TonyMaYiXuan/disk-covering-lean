module

public import DiskCovering.N16.Root.Interface
public import DiskCovering.N16.Lower.Candidate.QuinticScalarFourierSemantics
public import DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis

@[expose] public section

/-! The scalar Fourier certificate and the analytic response use the same
proposal rows and edges.  This bridge proves their interpretation uniformly
in the node index, without inspecting individual input rows. -/

namespace DiskCovering.N16.Candidate.QuinticScalarResponseBridge

open DiskCovering.N16.Classification

open DiskCovering.N16.Root

open scoped BigOperators
open DiskCovering.N16.Candidate.Extension

theorem proposal_row_cast (v : Fin 38) (i : Fin 12) :
    (Candidate.QuinticScalarFrequency.proposalRow v i : ℝ) =
      fullResponse proposalResponse v i := by
  refine Fin.addCases (m := 12) (n := 26) (fun a => ?_) (fun a => ?_) v
  · simp [Candidate.QuinticScalarFrequency.proposalRow, fullResponse,
      DiskCovering.DirichletResponse.fullResponse, Fin.ext_iff];
      split_ifs <;> norm_num
  · have hnot : ¬ (Fin.natAdd 12 a).val < 12 := by
      change ¬ (12 + a.val < 12)
      omega
    have hproposal (a : Fin 26) :
        (Candidate.QuinticScalarFrequency.runtimeResponseProposal a i : ℝ) =
          proposalResponse a i := by
      rw [Candidate.QuinticScalarFrequency.runtimeResponseProposal_eq]
      rfl
    simpa [Candidate.QuinticScalarFrequency.proposalRow, hnot, fullResponse,
      DiskCovering.DirichletResponse.fullResponse] using hproposal a

theorem proposal_difference_cast (e : Fin 54) :
    (fun i : Fin 12 =>
      (Candidate.QuinticScalarFrequency.proposalDifference e i : ℝ)) =
        Candidate.QuinticResponseAnalysis.proposalDifference e := by
  funext i
  simp only [Candidate.QuinticScalarFrequency.proposalDifference, Rat.cast_sub,
    Candidate.QuinticResponseAnalysis.proposalDifference,
    HarmonicFourier.difference]
  rw [Candidate.QuinticScalarFrequency.runtimeEdges_eq,
    proposal_row_cast, proposal_row_cast]

theorem proposal_rod_fourier (e : Fin 54) (θ : Fin 12 → ℝ) :
    HarmonicFourier.quadratic
        (Candidate.QuinticResponseAnalysis.proposalDifference e) θ =
      ∑ m : Fin 67, Candidate.QuinticScalarFourierSemantics.proposalRodTerm e m θ := by
  have h := Candidate.QuinticScalarFourierSemantics.proposal_rod_quadratic_fourier e θ
  rw [proposal_difference_cast] at h
  exact h

theorem actual_rod_fourier_error (root : RootFiniteFacts)
    (θ : Fin 12 → ℝ) (e : Fin 54) :
    |sqDist (realization θ (Candidate.Input.edges e).1)
        (realization θ (Candidate.Input.edges e).2) -
      (∑ m : Fin 67,
        Candidate.QuinticScalarFourierSemantics.proposalRodTerm e m θ)| ≤
      10*(1/10^20 : ℝ) := by
  have h := Candidate.QuinticResponseAnalysis.actualRodSquared_error root θ e
  rw [proposal_rod_fourier] at h
  exact h

end DiskCovering.N16.Candidate.QuinticScalarResponseBridge

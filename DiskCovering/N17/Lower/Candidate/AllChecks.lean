module

public import DiskCovering.N17.Lower.Candidate.AllData
meta import DiskCovering.N17.Lower.Candidate.AllData
public import DiskCovering.N17.Lower.Candidate.StageInput
meta import DiskCovering.N17.Lower.Candidate.StageInput

@[expose] public section

/-! All original localization objectives through the accepted SparseGram
checker used by Energy.Graph.GramAffineBound. The complete node trace is retained. -/

namespace DiskCovering.N17.Lower.Candidate.AllChecks

open scoped BigOperators
open Energy.Graph.GramAffineBound Energy.Graph.Exact.SparseGram

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem actual_checks : ∀ i : Fin 26, checkInput (DiskCovering.N17.Lower.Candidate.AllData.input i) = true := by
  native_decide

theorem actual_objectives : ∀ i : Fin 26,
    (∀ j k : Fin 49,
      ((DiskCovering.N17.Lower.Candidate.AllData.input i).objective.toRow 49 12).coefficient (.inl (j,k)) = 0) ∧
    (∀ j : Fin 12,
      ((DiskCovering.N17.Lower.Candidate.AllData.input i).objective.toRow 49 12).coefficient (.inr j) =
        (Stages.Input.claim i).coefficient j.val) ∧
    (DiskCovering.N17.Lower.Candidate.AllData.input i).constant = 0 ∧
    (DiskCovering.N17.Lower.Candidate.AllData.input i).bound = (Stages.Input.claim i).bound := by
  native_decide

/-- The checker bounds the original signed objective, keeping all twelve
free gap coordinates independent. No phase interval is a premise here. -/
theorem target_bound (i : Fin 26) (x y : Fin 49 → ℝ) (gap : Fin 12 → ℝ)
    (hle : ∀ k, ((DiskCovering.N17.Lower.Candidate.AllData.input i).problem.leRow k).eval (coordinates x y gap) ≤
      ((DiskCovering.N17.Lower.Candidate.AllData.input i).problem.leRow k).rhs)
    (heq : ∀ k, ((DiskCovering.N17.Lower.Candidate.AllData.input i).problem.eqRow k).eval (coordinates x y gap) =
      ((DiskCovering.N17.Lower.Candidate.AllData.input i).problem.eqRow k).rhs)
    (hnorm : ∀ j, (x j)^2 + (y j)^2 ≤ 1) :
    (Stages.Input.claim i).Holds (phase gap) := by
  have h := checkInput_sound (DiskCovering.N17.Lower.Candidate.AllData.input i) (actual_checks i) x y gap hle heq hnorm
  rcases actual_objectives i with ⟨hg,hp,hc,hb⟩
  have he := Energy.Graph.GramAffineBound.Row.eval_of_phase ((DiskCovering.N17.Lower.Candidate.AllData.input i).objective.toRow 49 12)
    (fun j => (Stages.Input.claim i).coefficient j.val) hg hp x y gap
  change ((DiskCovering.N17.Lower.Candidate.AllData.input i).objective.toRow 49 12).eval (coordinates x y gap) +
    ((DiskCovering.N17.Lower.Candidate.AllData.input i).constant : ℝ) ≤ ((DiskCovering.N17.Lower.Candidate.AllData.input i).bound : ℝ) at h
  rw [he,hc,hb] at h
  unfold Stages.Claim.Holds
  rw [Stages.Claim.value_phase]
  simpa only [Rat.cast_zero,add_zero] using h

end DiskCovering.N17.Lower.Candidate.AllChecks

module

public import DiskCovering.N27.Lower.B14.K9.ShellLabels
meta import DiskCovering.N27.Lower.B14.K9.ShellLabels
public import DiskCovering.N27.Lower.B14.Elimination.SupportCensusComplete
meta import DiskCovering.N27.Lower.B14.Elimination.SupportCensusComplete

@[expose] public section


/-! The complete finite support census consumes the real competitor's
existing boundary, its physical owner labels and its actual outside faces. -/
namespace DiskCovering.N27.Lower.B14.K9.Classification.NineShellLabels
open DiskCovering.N27.Lower.Classification (ActualCompetitor)

open DiskCovering.N27.Lower.Classification.ShortPaths
open Elimination.Residual.B14SupportCensus
noncomputable section

theorem short_step : ∀ a b : Fin 14, a ≠ b → cyclicSpan a b ≤ 2 →
    ∃ d : Fin 4, stepNext a d = b := by
  native_decide

theorem next_eq_shellNext (j : Fin 9) : next j = shellNext j := by
  fin_cases j <;> rfl

theorem next_ne (j : Fin 9) : next j ≠ j := by
  fin_cases j <;> decide +kernel

variable {R : ℝ} (C : ActualCompetitor R)

theorem support_valid (hB : C.owners.card = 14)
    (hk : C.interfaceShell.card = 9) : Valid (support C hB hk) := by
  refine ⟨support_injective C hB hk, ?_⟩
  intro j
  have hne : support C hB hk j ≠ support C hB hk (next j) := by
    intro h
    exact next_ne j ((support_injective C hB hk h).symm)
  have hs := support_neighbor_span C hB hk j
  simpa only [next_eq_shellNext] using short_step _ _ hne hs

/-- The classification and all nine face incidences use the same injective
physical disk-label map. It requires no support-order assumption. -/
theorem actual_classification (hB : C.owners.card = 14)
    (hk : C.interfaceShell.card = 9) :
    Represented (support C hB hk) ∧ Function.Injective (center C hB hk) ∧
      ∀ j k, center C hB hk (corner (support C hB hk) j k) ∈ (face C hk j).val :=
  ⟨all_supports_represented (support_valid C hB hk),
    center_injective C hB hk, face_binding C hB hk⟩

end
end DiskCovering.N27.Lower.B14.K9.Classification.NineShellLabels

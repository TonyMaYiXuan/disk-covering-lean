module

public import DiskCovering.N17.Lower.Residual.AllData
meta import DiskCovering.N17.Lower.Residual.AllData

@[expose] public section

/-! Full original 62-certificate arithmetic endpoint. This module uses the
shared checked Gram kernel `Energy.Graph.GramAffineBound`. Every original node, row and
multiplier is retained. The physical provider is `RoleNecessary.lean`.
No external PASS is a proof dependency. -/
namespace DiskCovering.N17.Lower.Residual.AllChecks

open scoped BigOperators
open Energy.Graph.GramAffineBound Energy.Graph.Exact.SparseGram DiskCovering.N17.Lower.Residual.AllData

set_option maxHeartbeats 0

theorem actual_checks : ∀ i : Fin 62, checkInput (input i) = true := by
  native_decide

theorem actual_objectives : ∀ i : Fin 62,
    (input i).objective.gram = #[] ∧ (input i).objective.phase = #[] ∧
    (input i).constant = 0 ∧ (input i).bound < 0 := by
  native_decide

theorem original_dimensions :
    (∀ i : Fin 23, boundaryCount ⟨i.val, by omega⟩ = 11) ∧
    (∀ i : Fin 37, boundaryCount ⟨23 + i.val, by omega⟩ = 12) ∧
    (∀ i : Fin 2, boundaryCount ⟨60 + i.val, by omega⟩ = 13) := by
  native_decide

/-- The pure finite certificate implies inconsistency of its complete actual
necessary system. No unknown physical coordinate is set to a harmonic value. -/
theorem exclusion_unrealizable (i : Fin 62)
    (x y : Fin (input i).n → ℝ) (gap : Fin (input i).b → ℝ)
    (hle : ∀ k, ((input i).problem.leRow k).eval (coordinates x y gap) ≤
      ((input i).problem.leRow k).rhs)
    (heq : ∀ k, ((input i).problem.eqRow k).eval (coordinates x y gap) =
      ((input i).problem.eqRow k).rhs)
    (hnorm : ∀ j, (x j)^2 + (y j)^2 ≤ 1) : False := by
  have h := checkInput_sound (input i) (actual_checks i) x y gap hle heq hnorm
  rcases actual_objectives i with ⟨hg, hp, hc, hb⟩
  have heval : ((input i).objective.toRow (input i).n (input i).b).eval
      (coordinates x y gap) = 0 := by
    simp [Energy.Graph.GramAffineBound.Row.eval, linear, Energy.Graph.Exact.SparseGram.PackedRow.toRow, Energy.Graph.Exact.SparseGram.PackedRow.gramCoefficient,
      Energy.Graph.Exact.SparseGram.PackedRow.phaseCoefficient, hg, hp]
  rw [heval, hc] at h
  have hn : ((input i).bound : ℝ) < 0 := by exact_mod_cast hb
  have hz : (0 : ℝ) ≤ (input i).bound := by
    simpa only [Rat.cast_zero, add_zero] using h
  exact (not_le_of_gt hn) hz

end DiskCovering.N17.Lower.Residual.AllChecks

module

public import DiskCovering.N11.Lower.Residual.Compressed.FixedChecks
public import DiskCovering.N11.Lower.Residual.Compressed.RealizationSound
public import DiskCovering.N11.Lower.Classification.WeakCensusInput
public import DiskCovering.N11.Lower.Classification.Targets

@[expose] public section

/-! Parameterized adapter from the two fixed finite gates to the public
quantitative residual lower bound. It imports the fixed data but neither
actual-gate proof, so its semantic chain can be checked independently of
finite acceptance. -/
namespace DiskCovering.N11.Lower.Residual.Compressed.ProofTasks

open scoped BigOperators
open DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residualThreshold_eq_tPlus :
    (threshold : ℝ) = DiskCovering.N11.Lower.Classification.LowerTargets.tPlus + (1 / 2500 : ℝ) := by
  norm_num [threshold, target, margin, DiskCovering.N11.Lower.Classification.LowerTargets.tPlus,
    Candidate.CandidateInput.thresholdSquareUpper]

/-- The complete 39-mode graph and polynomial chain gives a strict quantitative
lower bound for every retained original realization, including the wheel. -/
theorem residualQuantitativeLower_of_checks (hchecks : FixedChecks) :
    ∀ k : Fin 54, k ∈ Classification.WeakCensus11.keepSlots →
      ∀ (θ : DiskCovering.N11.Lower.Residual.ResidualGeometry.Angle) (z : ℕ → Point) (ρ : ℝ),
        DiskCovering.N11.Lower.Residual.ResidualGeometry.Realization (DiskCovering.N11.Lower.Residual.ResidualGeometry.actualCases k) θ z ρ →
          DiskCovering.N11.Lower.Classification.LowerTargets.tPlus + (1 / 2500 : ℝ) ≤ ρ ^ 2 := by
  intro k hk θ z ρ hreal
  have hg := actual_graph_checks hchecks
  have hp := actual_polynomial_checks hchecks
  have hthreshold : threshold ≤ ρ ^ 2 := by
    by_cases hzero : k = 0
    · subst k
      exact realized_threshold (Or.inr rfl) (Or.inr rfl)
        (DiskCovering.N11.Lower.Residual.ResidualGeometry.actualCases 0) actual.wheelGraph actual.wheelTable
        actual.wheelPolynomial hg.2.2.2.2.2 hg.2.2.1
        hp.2.2.1 hp.2.2.2.2.2 θ z ρ hreal
    · have hn : k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 3 := by
        simpa [Classification.WeakCensus11.keepSlots] using hk
      have hn0 : k.val ≠ 0 := by
        intro he
        apply hzero
        exact Fin.ext he
      have hn1 : k.val ≠ 1 := by
        intro he
        apply hn.1
        exact Fin.ext he
      have hn2 : k.val ≠ 2 := by
        intro he
        apply hn.2.1
        exact Fin.ext he
      have hn3 : k.val ≠ 3 := by
        intro he
        apply hn.2.2
        exact Fin.ext he
      have hlow : 4 ≤ k.val := by omega
      by_cases h37 : k.val < 37
      · let j : Fin 33 := ⟨k.val - 4, by omega⟩
        have hj : (⟨j.val + 4, by have hj0 := j.isLt; omega⟩ : Fin 54) = k := by
          apply Fin.ext
          dsimp [j]
          omega
        have hreal' : DiskCovering.N11.Lower.Residual.ResidualGeometry.Realization
            (DiskCovering.N11.Lower.Residual.ResidualGeometry.actualCases
              ⟨j.val + 4, by have hj0 := j.isLt; omega⟩) θ z ρ := by
          simpa only [hj] using hreal
        exact realized_threshold (Or.inl rfl) (Or.inl rfl) _
          (actual.ordinary9 (ordinary9Ref j)).graph actual.table9
          (actual.ordinary9 (ordinary9Ref j)).polynomial
          (hg.2.2.2.1 j) (hg.1 (ordinary9Ref j)) hp.1
          (hp.2.2.2.1 (ordinary9Ref j)) θ z ρ hreal'
      · let j : Fin 17 := ⟨k.val - 37, by have hk0 := k.isLt; omega⟩
        have hj : (⟨j.val + 37, by have hj0 := j.isLt; omega⟩ : Fin 54) = k := by
          apply Fin.ext
          dsimp [j]
          omega
        have hreal' : DiskCovering.N11.Lower.Residual.ResidualGeometry.Realization
            (DiskCovering.N11.Lower.Residual.ResidualGeometry.actualCases
              ⟨j.val + 37, by have hj0 := j.isLt; omega⟩) θ z ρ := by
          simpa only [hj] using hreal
        exact realized_threshold (Or.inr rfl) (Or.inl rfl) _
          (actual.ordinary10 j).graph actual.table10
          (actual.ordinary10 j).polynomial
          (hg.2.2.2.2.1 j) (hg.2.1 j) hp.2.1
          (hp.2.2.2.2.1 j) θ z ρ hreal'
  rw [residualThreshold_eq_tPlus] at hthreshold
  exact hthreshold


end
end DiskCovering.N11.Lower.Residual.Compressed.ProofTasks

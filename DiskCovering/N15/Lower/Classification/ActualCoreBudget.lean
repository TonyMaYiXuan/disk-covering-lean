module

public import DiskCovering.N15.Lower.Classification.CapacityAggregation

@[expose] public section

/-!
The scalar analysis is applied to the same responsibility variables
produced from the real competitor.  This modular lemma accepts the
direction-covering sum explicitly.  `SupportedGeometry` derives that sum
from actual same-face rods and ray coverage, and `InnerCycle` supplies the
ray coverage from the real nonzero angular boundary chain.
-/

namespace DiskCovering.N15.Lower.Classification

open scoped BigOperators

noncomputable section

namespace ActualBoundaryData

variable {ρ : ℝ} (D : ActualBoundaryData ρ)

theorem responsibility_physical (hρ : ρ < radiusMajorant)
    (i : Fin D.boundaryCount) : PhysicalResponsibility (D.responsibility i) := by
  have hρhalf : ρ < 1 / 2 :=
    hρ.trans (radiusMajorant_lt_one_third.trans (by norm_num))
  have hsin := D.cycle.halfArc_sine_le D.prepared.normalizedCover
    hρhalf D.prepared.cover i
  have hapos := D.cycle.halfArc_pos i
  have hahi := D.cycle.halfArc_lt_pi_div_six D.prepared.normalizedCover hρhalf i
  have ha := Real.arcsin_le_arcsin (hsin.trans hρ.le)
  rw [Real.arcsin_sin
    (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ D.cycle.halfArc i)
    (by linarith [Real.pi_pos] : D.cycle.halfArc i ≤ Real.pi / 2)] at ha
  refine ⟨(D.responsibility_pos i).le, ?_⟩
  apply (le_div_iff₀ Real.pi_pos).mpr
  change D.responsibility i * Real.pi ≤ Real.arcsin radiusMajorant
  change Real.pi * D.responsibility i ≤ Real.arcsin radiusMajorant at ha
  nlinarith

/-- Once a real supported circle has the direction-covering inequality,
the full original competitor count and the distinct-guard conclusion
follow from the already-proved scalar analysis. -/
theorem counts_of_supported_direction_cover (hρ : ρ < radiusMajorant)
    {k : ℕ} (guard : Fin k → Fin D.boundaryCount)
    (hk3 : 3 ≤ k) (hkI : k ≤ D.innerCount)
    (hcover : (1 : ℝ) ≤ ∑ b ∈ guardOwners guard,
      guardCapacity guard D.responsibility b) :
    D.prepared.m = 15 ∧ k = D.innerCount ∧ (guardOwners guard).card = k ∧
      ((D.boundaryCount = 10 ∧ D.innerCount = 5) ∨
        (D.boundaryCount = 11 ∧ D.innerCount = 4)) := by
  have h := small_core_counts_of_direction_cover guard D.responsibility
    (D.ten_le_boundaryCount hρ) D.actual_count_budget hk3 hkI
    (D.responsibility_physical hρ) D.responsibility_sum hcover
  have he := D.boundary_add_inner
  rcases h with ⟨hB, hI, hk, hK⟩ | ⟨hB, hI, hk, hK⟩
  · refine ⟨by omega, by omega, by omega, Or.inl ⟨hB, hI⟩⟩
  · refine ⟨by omega, by omega, by omega, Or.inr ⟨hB, hI⟩⟩

end ActualBoundaryData

end
end DiskCovering.N15.Lower.Classification

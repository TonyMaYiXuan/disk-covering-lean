module

public import DiskCovering.N16.Lower.Classification.TwoCoreCoreCycle
public import DiskCovering.N16.Lower.Classification.FourCycleSupportExit
public import DiskCovering.N16.Lower.Classification.FiveCycleSupportExit

@[expose] public section

/-! The actual four/five-point core has pairwise distinct BII owners. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model

noncomputable section

/-- The two cycle lengths use their respective already-proved repeated-owner
exclusions; no new geometric or classification premise is required. -/
theorem TwoCoreSupportedCycle.support_injective
    {ρ : ℝ} {s : TwoCoreInput ρ} {n : ℕ} {hn : n = s.I}
    (c : TwoCoreSupportedCycle ρ s n hn) : Function.Injective c.cycle.support := by
  have hn45 : n = 4 ∨ n = 5 := by rcases s.counts with h | h <;> omega
  rcases hn45 with h4 | h5
  · cases h4
    exact fourCycle_support_injective c.cycle c.winding_ne
  · cases h5
    apply fiveCycle_support_injective c.cycle
    · rw [c.boundary_eq]
      rcases s.counts with h | h <;> omega
    · exact c.winding_ne

/-- The actual core cycle, its real BII face rows and its pairwise-distinct
boundary supports are supplied together for the census. -/
theorem twoCore_has_injective_supported_cycle
    (ρ : ℝ) (s : TwoCoreInput ρ) (n : ℕ) (hn : n = s.I) :
    ∃ c : TwoCoreSupportedCycle ρ s n hn, Function.Injective c.cycle.support := by
  obtain ⟨c⟩ := twoCore_supported_cycle ρ s n hn
  exact ⟨c, c.support_injective⟩

end
end DiskCovering.N16.Lower.Classification

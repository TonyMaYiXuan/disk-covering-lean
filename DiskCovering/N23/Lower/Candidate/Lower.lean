module

public import DiskCovering.N23.Lower.Candidate.DomainFacts

@[expose] public section

open DiskCovering.N23.Root.Internal (radius centers)

/-! The fixed 99-rod candidate lower bound, with all internal root and
full-domain analytic obligations supplied. Actual topology-to-network
bindings belong to Classification and are not silently assumed here. -/
namespace DiskCovering.N23.Lower.Candidate

theorem radius_le_of_realization {ρ : ℝ} (R : Network.GappedRealization ρ) : radius ≤ ρ :=
  Continuous.radius_le_of_realization RootFacts.data RootFacts.facts DomainFacts.facts R

theorem strict_realization_impossible {ρ : ℝ} (hρ : ρ < radius)
    (R : Network.GappedRealization ρ) : False :=
  (not_le_of_gt hρ) (radius_le_of_realization R)

end DiskCovering.N23.Lower.Candidate

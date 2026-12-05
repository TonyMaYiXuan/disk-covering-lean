module

public import DiskCovering.N16.Root.StressSemantics
public import DiskCovering.N16.Root.Interface
public import DiskCovering.N16.Lower.Candidate.Lower
public import DiskCovering.N16.Lower.Candidate.HarmonicExtension
public import DiskCovering.Energy.Analytic.VarianceCertificate

@[expose] public section

/-! Finish the original full-angle target from the two uniform analytic
bounds. Exact weights, anchors, harmonic balance, and positive test length
are supplied here; the remaining bounds retain their complete angle domain. -/

namespace DiskCovering.N16.Candidate.AnalyticAssembly

open DiskCovering.N16.Classification

open DiskCovering.N16.Root

open scoped BigOperators
open Candidate.Extension DiskCovering.N16.Candidate DiskCovering.N16.Root

theorem harmonicCertificate_of_bounds
    (root : RootFiniteFacts) (balance : RootBalanceFacts)
    (hrod : ∀ θ, Candidate.OrderedDomain θ → ∀ e : Candidate.Edge,
      sqDist (realization θ (Candidate.Input.edges e).1)
        (realization θ (Candidate.Input.edges e).2) ≤ 2 * radius^2)
    (hgap : ∀ θ, Candidate.OrderedDomain θ →
      0 ≤ targetVarianceGap Candidate.Input.edges Root.StressModel.weights
        (realization θ) radius (3/20 : ℝ)) : HarmonicCertificate := by
  have hw := root_weights_positive_of_facts root
  have hsum := root_weight_sum_of_multiplier_sum balance.multiplier_sum
  refine ⟨fun e => (hw e).le, hsum, ?_⟩
  intro θ hθ
  refine ⟨realization θ, realization_anchors θ,
    (fun v hv => realization_balance root θ v hv), ?_, hgap θ hθ, ?_⟩
  · intro e
    apply variance_three_twentieths_condition (length_nonneg _) radius_positive
    rw [length_sq]
    exact hrod θ hθ e
  · exact weightedRodLength_pos_of_variance_gap _ _ _ radius_positive
      (by norm_num) hw hsum (hgap θ hθ)

theorem candidateLower_of_bounds
    (root : RootFiniteFacts) (balance : RootBalanceFacts)
    (hrod : ∀ θ, Candidate.OrderedDomain θ → ∀ e : Candidate.Edge,
      sqDist (realization θ (Candidate.Input.edges e).1)
        (realization θ (Candidate.Input.edges e).2) ≤ 2 * radius^2)
    (hgap : ∀ θ, Candidate.OrderedDomain θ →
      0 ≤ targetVarianceGap Candidate.Input.edges Root.StressModel.weights
        (realization θ) radius (3/20 : ℝ)) : CandidateLowerGoal :=
  candidate_lower_of_harmonic_certificate
    (harmonicCertificate_of_bounds root balance hrod hgap)

end DiskCovering.N16.Candidate.AnalyticAssembly

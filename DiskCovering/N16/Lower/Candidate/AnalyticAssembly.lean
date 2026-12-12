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

namespace DiskCovering.N16.Lower.Candidate.AnalyticAssembly
open Energy.Analytic (weightedRodLength_pos_of_variance_gap)
open Energy.Harmonic (targetVarianceGap variance_three_twentieths_condition)
open Geometry.Basic (length_nonneg length_sq)



open DiskCovering.N16.Root

open scoped BigOperators
open DiskCovering.N16.Lower.Candidate.Extension DiskCovering.N16.Root

theorem harmonicCertificate_of_bounds
    (root : RootFiniteFacts) (balance : RootBalanceFacts)
    (hrod : ∀ θ, DiskCovering.N16.Lower.Candidate.OrderedDomain θ → ∀ e : DiskCovering.N16.Lower.Candidate.Edge,
      sqDist (realization θ (DiskCovering.N16.Lower.Candidate.Input.edges e).1)
        (realization θ (DiskCovering.N16.Lower.Candidate.Input.edges e).2) ≤ 2 * radius^2)
    (hgap : ∀ θ, DiskCovering.N16.Lower.Candidate.OrderedDomain θ →
      0 ≤ targetVarianceGap DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights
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
    (hrod : ∀ θ, DiskCovering.N16.Lower.Candidate.OrderedDomain θ → ∀ e : DiskCovering.N16.Lower.Candidate.Edge,
      sqDist (realization θ (DiskCovering.N16.Lower.Candidate.Input.edges e).1)
        (realization θ (DiskCovering.N16.Lower.Candidate.Input.edges e).2) ≤ 2 * radius^2)
    (hgap : ∀ θ, DiskCovering.N16.Lower.Candidate.OrderedDomain θ →
      0 ≤ targetVarianceGap DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights
        (realization θ) radius (3/20 : ℝ)) : CandidateLowerGoal :=
  candidate_lower_of_harmonic_certificate
    (harmonicCertificate_of_bounds root balance hrod hgap)

end DiskCovering.N16.Lower.Candidate.AnalyticAssembly

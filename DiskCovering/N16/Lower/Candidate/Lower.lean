module

public import DiskCovering.N16.Root.StressModel
public import DiskCovering.Energy.Harmonic.HarmonicFlow

@[expose] public section

namespace DiskCovering.N16.Candidate

open DiskCovering.N16.Root

open scoped BigOperators
noncomputable section

theorem harmonic_core_lower
    (a z : Candidate.Node → Point)
    (w : Candidate.Edge → ℝ) (c ρ : ℝ)
    (hr : 0 < radius)
    (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e, w e = 1)
    (hanchors : ∀ v ∈ Candidate.anchorSet, a v = z v)
    (hfree : ∀ v ∉ Candidate.anchorSet,
      divergence (fun e => (Candidate.Input.edges e).1)
        (fun e => (Candidate.Input.edges e).2)
        (weightedForce Candidate.Input.edges w a) v = (0,0))
    (hc : ∀ e, c *
      (length (vsub (a (Candidate.Input.edges e).1)
        (a (Candidate.Input.edges e).2)) + radius)^2 ≤ radius^2)
    (hgap : 0 ≤ targetVarianceGap Candidate.Input.edges w a radius c)
    (hpositive : 0 < weightedRodLength Candidate.Input.edges w a)
    (hrods : Candidate.CoreRods z ρ) :
    radius ≤ ρ := by
  apply harmonic_variance_lower_bound Candidate.Input.edges w a z Candidate.anchorSet
    hr hw hsum hanchors hfree hc hgap hpositive
  exact hrods

theorem harmonic_core_lower_from_energy
    (a z : Candidate.Node → Point)
    (w : Candidate.Edge → ℝ) (ρ : ℝ)
    (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e, w e = 1)
    (hanchors : ∀ v ∈ Candidate.anchorSet, a v = z v)
    (hfree : ∀ v ∉ Candidate.anchorSet,
      divergence (fun e => (Candidate.Input.edges e).1)
        (fun e => (Candidate.Input.edges e).2)
        (weightedForce Candidate.Input.edges w a) v = (0,0))
    (hrod_sq : ∀ e, length (vsub (a (Candidate.Input.edges e).1)
      (a (Candidate.Input.edges e).2))^2 ≤ 2*radius^2)
    (henergy : radius^2 ≤ weightedEnergy Candidate.Input.edges w a)
    (e₀ : Candidate.Edge) (hweight : 0 < w e₀)
    (hdistinct : a (Candidate.Input.edges e₀).1 ≠ a (Candidate.Input.edges e₀).2)
    (hrods : Candidate.CoreRods z ρ) :
    radius ≤ ρ := by
  have hc : ∀ e, (3/20 : ℝ) *
      (length (vsub (a (Candidate.Input.edges e).1)
        (a (Candidate.Input.edges e).2)) + radius)^2 ≤ radius^2 := by
    intro e
    exact variance_three_twentieths_condition
      (length_nonneg _) radius_positive (hrod_sq e)
  have hgap : 0 ≤ targetVarianceGap Candidate.Input.edges w a radius (3/20 : ℝ) :=
    targetVarianceGap_nonneg_of_energy_lower Candidate.Input.edges w a
      radius_positive (by norm_num) hw henergy
  have hpositive : 0 < weightedRodLength Candidate.Input.edges w a :=
    weightedRodLength_pos_of_edge Candidate.Input.edges w a e₀ hw hweight hdistinct
  exact harmonic_core_lower a z w (3/20 : ℝ) ρ radius_positive hw hsum
    hanchors hfree hc hgap hpositive hrods

theorem harmonic_core_lower_from_anchor_models
    (θ : Candidate.Angle) (a z : Candidate.Node → Point)
    (w : Candidate.Edge → ℝ) (c ρ : ℝ)
    (hr : 0 < radius)
    (ha : ∀ i : Candidate.Anchor,
      a (Candidate.anchorNode i) = Candidate.circlePoint θ i)
    (hz : Candidate.AnchorAgreement z θ)
    (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e, w e = 1)
    (hfree : ∀ v ∉ Candidate.anchorSet,
      divergence (fun e => (Candidate.Input.edges e).1)
        (fun e => (Candidate.Input.edges e).2)
        (weightedForce Candidate.Input.edges w a) v = (0,0))
    (hc : ∀ e, c *
      (length (vsub (a (Candidate.Input.edges e).1)
        (a (Candidate.Input.edges e).2)) + radius)^2 ≤ radius^2)
    (hgap : 0 ≤ targetVarianceGap Candidate.Input.edges w a radius c)
    (hpositive : 0 < weightedRodLength Candidate.Input.edges w a)
    (hrods : Candidate.CoreRods z ρ) :
    radius ≤ ρ := by
  apply harmonic_core_lower a z w c ρ hr hw hsum
    (Candidate.anchor_models_agree_on_set ha hz) hfree hc hgap hpositive hrods

/-! Semantic payload expected from the exact harmonic/Bernstein certificate.
The weights are deliberately the exact `Root.StressModel.weights` at the bound
root; a rounded witness cannot discharge this structure. -/

structure HarmonicCertificate : Prop where
  weight_nonneg : ∀ e : Candidate.Edge, 0 ≤ Root.StressModel.weights e
  weight_sum : ∑ e : Candidate.Edge, Root.StressModel.weights e = 1
  extension : ∀ θ : Candidate.Angle, Candidate.OrderedDomain θ →
    ∃ a : Candidate.Node → Point,
      Candidate.AnchorAgreement a θ ∧
      (∀ v ∉ Candidate.anchorSet,
        divergence (fun e => (Candidate.Input.edges e).1)
          (fun e => (Candidate.Input.edges e).2)
          (weightedForce Candidate.Input.edges Root.StressModel.weights a) v = (0,0)) ∧
      (∀ e : Candidate.Edge, (3/20 : ℝ) *
        (length (vsub (a (Candidate.Input.edges e).1)
          (a (Candidate.Input.edges e).2)) + radius)^2 ≤ radius^2) ∧
      0 ≤ targetVarianceGap Candidate.Input.edges Root.StressModel.weights a radius (3/20 : ℝ) ∧
      0 < weightedRodLength Candidate.Input.edges Root.StressModel.weights a

abbrev ExactCandidateFacts := HarmonicCertificate

/-- Every ordered realization, with arbitrary shared free points. -/
def CandidateLowerGoal : Prop :=
  ∀ (θ : Candidate.Angle) (z : Candidate.Node → Point) (ρ : ℝ),
    Candidate.OrderedDomain θ → Candidate.AnchorAgreement z θ →
    0 ≤ ρ → Candidate.CoreRods z ρ → radius ≤ ρ

theorem candidate_lower_of_harmonic_certificate
    (h : HarmonicCertificate) : CandidateLowerGoal := by
  intro θ z ρ hθ hz _hρ hrods
  obtain ⟨a, ha, hfree, hc, hgap, hpositive⟩ := h.extension θ hθ
  have hanchors : ∀ v ∈ Candidate.anchorSet, a v = z v :=
    Candidate.anchor_models_agree_on_set ha hz
  exact harmonic_core_lower a z Root.StressModel.weights (3/20 : ℝ) ρ
    radius_positive h.weight_nonneg h.weight_sum hanchors hfree hc hgap
    hpositive hrods

def FullCandidateLowerGoal : Prop :=
  ∀ (θ : Candidate.Angle) (z : Fin 46 → Point) (ρ : ℝ),
    Candidate.OrderedDomain θ →
    (∀ i : Candidate.Anchor, z ⟨i.val,by omega⟩ = Candidate.circlePoint θ i) →
    0 ≤ ρ → Candidate.FullRods z ρ → radius ≤ ρ

theorem full_candidate_of_core (h : CandidateLowerGoal) : FullCandidateLowerGoal := by
  intro θ z ρ hθ ha hρ hrods
  exact h θ (Candidate.Restriction z) ρ hθ (Candidate.restricted_anchors ha) hρ
    (Candidate.core_rods_of_full hrods)

end
end DiskCovering.N16.Candidate

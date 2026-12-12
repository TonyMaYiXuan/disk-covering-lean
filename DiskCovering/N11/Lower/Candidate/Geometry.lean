module

public import DiskCovering.N11.Configuration
public import DiskCovering.N11.Lower.Candidate.Input
public import DiskCovering.Energy.Harmonic.HarmonicFlow

@[expose] public section

namespace DiskCovering.N11.Lower.Candidate
open Root (radius_positive sourceEdges)
open Energy.Harmonic (harmonic_variance_lower_bound targetVarianceGap weightedRodLength)
open Geometry.Basic (length length_nonneg vsub)
open Energy.Graph (divergence weightedForce)
open scoped BigOperators
noncomputable section

/-! The semantic data for the compressed `(9,2,2547)` candidate.

The graph and the number of anchors are fixed by `ShapeData.sourceEdges`;
the finite Bernstein table is deliberately not copied into this semantic
module. Connecting its finite checks to `HarmonicCertificate` below remains
a proof obligation; an external acceptance report does not supply it. -/

abbrev Node := Fin 29
abbrev Edge := Fin 45
abbrev Anchor := Fin 9
abbrev Angle := Anchor → ℝ

def edges : Edge → Node × Node := sourceEdges

def anchorNode (i : Anchor) : Node := ⟨i.val, by omega⟩

def centerNode (i : Fin 11) : Node := ⟨9 + i.val, by omega⟩

def anchorSet : Finset Node := Finset.univ.filter (fun v => v.val < 9)

theorem mem_anchorSet_iff (v : Node) : v ∈ anchorSet ↔ v.val < 9 := by
  simp [anchorSet]

def circlePoint (θ : Angle) (i : Anchor) : Point :=
  (Real.cos (θ i), Real.sin (θ i))

def angleAt (θ : Angle) (i : ℕ) : ℝ :=
  if h : i < 9 then θ ⟨i, h⟩ else 2 * Real.pi

def gap (θ : Angle) (i : Anchor) : ℝ :=
  angleAt θ (i.val + 1) - angleAt θ i.val

def OrderedDomain (θ : Angle) : Prop :=
  θ 0 = 0 ∧ ∀ i, 0 ≤ gap θ i ∧
    gap θ i ≤ (CandidateInput.gapCap : ℝ)

theorem gap_sum (θ : Angle) (hzero : θ 0 = 0) :
    ∑ i : Anchor, gap θ i = 2 * Real.pi := by
  let f : ℕ → ℝ := fun i => angleAt θ (i + 1) - angleAt θ i
  have hconvert : (∑ i : Anchor, gap θ i) =
      ∑ i ∈ Finset.range 9, f i := by
    simpa [f, gap] using (Fin.sum_univ_eq_sum_range f 9)
  rw [hconvert, Finset.sum_range_sub]
  simp [angleAt, hzero]

def AnchorAgreement (z : Node → Point) (θ : Angle) : Prop :=
  ∀ i, z (anchorNode i) = circlePoint θ i

def CoreRods (z : Node → Point) (ρ : ℝ) : Prop :=
  ∀ e : Edge, length (vsub (z (edges e).1) (z (edges e).2)) ≤ ρ

def balancedAt (w : Edge → ℝ) (a : Node → Point) (v : Node) : Prop :=
  divergence (fun e => (edges e).1) (fun e => (edges e).2)
    (weightedForce edges w a) v = (0, 0)

def varianceCoefficient : ℝ := (CandidateInput.varianceCoefficient : ℝ)
def rodSquaredFactor : ℝ := (CandidateInput.rodSquaredFactor : ℝ)
def hessianLowerBound : ℝ := (CandidateInput.hessianLowerBound : ℝ)

theorem varianceCoefficient_pos : 0 < varianceCoefficient := by
  norm_num [varianceCoefficient, CandidateInput.varianceCoefficient]

theorem rodSquaredFactor_pos : 0 < rodSquaredFactor := by
  norm_num [rodSquaredFactor, CandidateInput.rodSquaredFactor]

theorem hessianLowerBound_pos : 0 < hessianLowerBound := by
  norm_num [hessianLowerBound, CandidateInput.hessianLowerBound]

/-! The sixth-variance coefficient and factor two admit a direct sum-of-squares
identity: 6*r^2 - (x+r)^2 = (3/2)*(2*r^2-x^2) + (1/2)*(x-2*r)^2.
No square-root or decimal intermediate is needed. -/
theorem variance_condition {x r : ℝ} (_hx : 0 ≤ x) (_hr : 0 < r)
    (hbound : x ^ 2 ≤ rodSquaredFactor * r ^ 2) :
    varianceCoefficient * (x + r) ^ 2 ≤ r ^ 2 := by
  have hbound' : x ^ 2 ≤ (2 : ℝ) * r ^ 2 := by
    simpa [rodSquaredFactor, CandidateInput.rodSquaredFactor] using hbound
  have hc : varianceCoefficient = (1/6 : ℝ) := by
    norm_num [varianceCoefficient, CandidateInput.varianceCoefficient]
  rw [hc]
  nlinarith [sq_nonneg (x - 2*r)]

/-- Continuous semantic premises still to be derived from finite checks for
    the fixed 45-edge graph; this structure is not a finite certificate. -/
structure HarmonicCertificate where
  weights : Edge → ℝ
  weight_nonneg : ∀ e, 0 ≤ weights e
  weight_sum : ∑ e, weights e = 1
  extension : ∀ θ, OrderedDomain θ →
    ∃ a : Node → Point,
      AnchorAgreement a θ ∧
      (∀ v, v ∉ anchorSet → balancedAt weights a v) ∧
      (∀ e, length (vsub (a (edges e).1) (a (edges e).2)) ^ 2 ≤
        rodSquaredFactor * radius ^ 2) ∧
      0 ≤ targetVarianceGap edges weights a radius varianceCoefficient ∧
      0 < weightedRodLength edges weights a

abbrev ExactCandidateFacts := HarmonicCertificate

def CandidateLowerGoal : Prop :=
  ∀ (θ : Angle) (z : Node → Point) (ρ : ℝ),
    OrderedDomain θ → AnchorAgreement z θ → 0 ≤ ρ → CoreRods z ρ →
    radius ≤ ρ

theorem anchor_agreement_on_set {a z : Node → Point} {θ : Angle}
    (ha : AnchorAgreement a θ) (hz : AnchorAgreement z θ) :
    ∀ v, v ∈ anchorSet → a v = z v := by
  intro v hv
  have hlt : v.val < 9 := (mem_anchorSet_iff v).mp hv
  let i : Anchor := ⟨v.val, hlt⟩
  have hi : v = anchorNode i := by
    apply Fin.ext
    rfl
  rw [hi, ha i, hz i]

theorem candidate_lower_of_harmonic_certificate
    (h : HarmonicCertificate) : CandidateLowerGoal := by
  intro θ z ρ hθ hz hρ hrods
  obtain ⟨a, ha, hfree, hbound, hgap, hpositive⟩ := h.extension θ hθ
  have hanchors : ∀ v, v ∈ anchorSet → a v = z v :=
    anchor_agreement_on_set ha hz
  have hc : ∀ e, varianceCoefficient *
      (length (vsub (a (edges e).1) (a (edges e).2)) + radius)^2 ≤ radius^2 := by
    intro e
    apply variance_condition (length_nonneg _) radius_positive
    exact hbound e
  apply harmonic_variance_lower_bound (r := radius) (c := varianceCoefficient)
    (ρ := ρ) edges h.weights a z anchorSet radius_positive h.weight_nonneg
    h.weight_sum hanchors
  · intro v hv
    exact hfree v hv
  · exact hc
  · exact hgap
  · exact hpositive
  · exact hrods

theorem candidate_lower_of_exact_facts
    (h : ExactCandidateFacts) : CandidateLowerGoal :=
  candidate_lower_of_harmonic_certificate h

end
end DiskCovering.N11.Lower.Candidate

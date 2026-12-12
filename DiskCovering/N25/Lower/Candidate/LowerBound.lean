module

public import DiskCovering.N25.Lower.Candidate.Angles
public import DiskCovering.N25.Lower.Candidate.ExactResponseActual
public import DiskCovering.Energy.Analytic.VarianceCertificate

@[expose] public section

/-! Consumption of the candidate's actual harmonic response.

The two analytic obligations below are deliberately separate from
`checkResponse`: exact contact and equilibrium identities do not certify a
lower bound on the whole angle domain.  The final theorem consumes the same
73 vertices and 128 rods as `Input.Realization`; no symmetry of a competing
realization is assumed. -/

namespace DiskCovering.N25.Lower.Candidate
open Root (radius radius_nonneg radius_pos)
open Energy.Analytic (weightedRodLength_pos_of_variance_gap)
open Energy.Harmonic (harmonic_variance_lower_bound targetVarianceGap targetVarianceGap_zero_of_contacts weightedRodLength)
open Energy.Graph (divergence weightedForce)
open Geometry.Basic (length length_nonneg length_sq vsub)

open scoped BigOperators
noncomputable section

def anchorSet : Finset Vertex :=
  Finset.univ.filter (fun v => v.val < 16)

def varianceGapFor (c : ResponseCertificate) (θ : Angle) : ℝ :=
  targetVarianceGap edges (weight c) (harmonic c θ) radius (1/10)

def varianceGap (θ : Angle) : ℝ := varianceGapFor actualResponse θ

/-- Curvature may be proved on the larger simplex, where gaps need not be
nonnegative.  This is stronger than the property needed by a realization. -/
def VarianceGapGoal : Prop :=
  ∀ θ : Angle, CapSimplex θ → 0 ≤ varianceGap θ

/-- This bound is needed only on genuine cyclically ordered angles. -/
def HarmonicRodBoundGoal : Prop :=
  ∀ θ : Angle, OrderedDomain θ → ∀ e : Edge,
    sqDist (harmonic actualResponse θ (edges e).1)
      (harmonic actualResponse θ (edges e).2) ≤ (9/2 : ℝ)*radius^2

theorem variance_one_tenth_condition {x r : ℝ}
    (hx : 0 ≤ x) (hr : 0 < r) (hrod : x^2 ≤ (9/2 : ℝ)*r^2) :
    (1/10 : ℝ)*(x+r)^2 ≤ r^2 := by
  have hb : x ≤ (17/8 : ℝ)*r := by
    by_contra hn
    have hp : 0 < (x-(17/8 : ℝ)*r)*(x+(17/8 : ℝ)*r) :=
      mul_pos (sub_pos.mpr (lt_of_not_ge hn)) (by positivity)
    nlinarith [sq_nonneg r]
  have hp := mul_le_mul_of_nonneg_right hb hr.le
  nlinarith [sq_nonneg r]

theorem realization_rods_length {θ : Angle} {z : Vertex → Point} {ρ : ℝ}
    (hz : Realization θ z ρ) (e : Edge) :
    length (vsub (z (edges e).1) (z (edges e).2)) ≤ ρ := by
  have hs : length (vsub (z (edges e).1) (z (edges e).2))^2 =
      sqDist (z (edges e).1) (z (edges e).2) := length_sq _
  have hn := length_nonneg (vsub (z (edges e).1) (z (edges e).2))
  have hr := hz.radius_nonneg
  have hb := hz.rods e
  nlinarith

/-- The response checker and the two pointwise analytic inequalities suffice.
This generic statement keeps the exact finite input binding visible. -/
theorem candidate_lower_of_response (c : ResponseCertificate)
    (hc : checkResponse c = true) (θ : Angle) (z : Vertex → Point) (ρ : ℝ)
    (hz : Realization θ z ρ)
    (hrod : ∀ e : Edge, sqDist (harmonic c θ (edges e).1)
      (harmonic c θ (edges e).2) ≤ (9/2 : ℝ)*radius^2)
    (hgap : 0 ≤ varianceGapFor c θ) : radius ≤ ρ := by
  have hw := response_weight_pos c hc
  have hsum := response_weight_sum c hc
  have ha : ∀ v ∈ anchorSet, harmonic c θ v = z v := by
    intro v hv
    have hv' : v.val < 16 := by simpa [anchorSet] using hv
    let i : Anchor := ⟨v.val, hv'⟩
    have heq : Fin.castAdd 57 i = v := by apply Fin.ext; rfl
    rw [← heq, harmonic_anchor c hc, hz.anchor]
  have hf : ∀ v ∉ anchorSet,
      divergence (fun e => (edges e).1) (fun e => (edges e).2)
        (weightedForce edges (weight c) (harmonic c θ)) v = (0,0) := by
    intro v hv
    have hv' : 16 ≤ v.val := by
      have hnv : ¬ v.val < 16 := by simpa [anchorSet] using hv
      omega
    let j : Fin 57 := ⟨v.val-16, by have := v.isLt; omega⟩
    have heq : Fin.natAdd 16 j = v := by apply Fin.ext; simp [j]; omega
    rw [← heq]
    exact harmonic_balance c hc θ j
  have hs : ∀ e : Edge,
      (1/10 : ℝ)*(length (vsub (harmonic c θ (edges e).1)
        (harmonic c θ (edges e).2))+radius)^2 ≤ radius^2 := by
    intro e
    apply variance_one_tenth_condition (length_nonneg _) radius_pos
    rw [length_sq]
    exact hrod e
  have hp : 0 < weightedRodLength edges (weight c) (harmonic c θ) :=
    weightedRodLength_pos_of_variance_gap edges (weight c) (harmonic c θ)
      radius_pos (by norm_num : (1/10 : ℝ) < 1) hw hsum hgap
  exact harmonic_variance_lower_bound edges (weight c) (harmonic c θ) z
    anchorSet radius_pos (fun e => (hw e).le) hsum ha hf hs hgap hp
    (realization_rods_length hz)

theorem candidate_lower_of_analytic_goals
    (hrod : HarmonicRodBoundGoal) (hgap : VarianceGapGoal)
    (θ : Angle) (z : Vertex → Point) (ρ : ℝ)
    (hθ : OrderedDomain θ) (hz : Realization θ z ρ) : radius ≤ ρ := by
  exact candidate_lower_of_response actualResponse actualResponse_check θ z ρ hz
    (hrod θ hθ) (hgap θ hθ.capSimplex)

/-- The candidate's contact identities give a zero value of the potential;
they do not assert nonnegativity at other angles. -/
theorem varianceGapFor_zero_of_contact_angles (c : ResponseCertificate)
    (hc : checkResponse c = true) (θ : Angle)
    (hθ : ∀ i : Anchor, circlePoint (θ i) = contact c (Fin.castAdd 57 i)) :
    varianceGapFor c θ = 0 := by
  unfold varianceGapFor
  rw [harmonic_reproduces c hc θ hθ]
  exact targetVarianceGap_zero_of_contacts edges (weight c) (contact c)
    radius (1/10) (response_weight_sum c hc) (contact_rods c hc)

end
end DiskCovering.N25.Lower.Candidate

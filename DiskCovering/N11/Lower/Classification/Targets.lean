module

public import DiskCovering.N11.Lower.Candidate.Geometry
public import DiskCovering.N11.Lower.Residual.Geometry

@[expose] public section

namespace DiskCovering.N11.Lower.Classification.LowerTargets
open Root (denominator radius_in_interval radius_positive upper upperNumerator)
open Geometry.Basic (length length_nonneg length_sq sqNorm vsub)
open Energy.Graph (weightedEnergy weightedEnergy_le)
open DiskCovering.N11.Lower.Candidate
open scoped BigOperators
noncomputable section

/-! The noncandidate certificates in the external proof lower the squared
radius by the strict rational threshold `T⁺`. It is larger than the exact
candidate radius squared by the certified root interval. -/

def tPlus : ℝ := (Candidate.CandidateInput.thresholdSquareUpper : ℝ)

theorem radius_sq_lt_tPlus : radius^2 < tPlus := by
  have hu := radius_in_interval.2
  have hr : 0 ≤ radius := radius_positive.le
  have hupper_pos : 0 < upper := radius_positive.trans_le hu
  have hsquare : radius^2 ≤ upper^2 := by nlinarith
  have hstrict : upper^2 < tPlus := by
    unfold upper upperNumerator denominator tPlus Candidate.CandidateInput.thresholdSquareUpper
    norm_num
  nlinarith

/-! The lower-bound layer has three separate obligations.  The first is the
candidate graph proved from the compressed harmonic certificate; the second
is the 54-type exclusion; the third is the reduction of an arbitrary cover
to one of those alternatives.  None of the declarations below treats an
external verifier's success message as a theorem. -/

def CandidateReduction (_centers : Fin 11 → Point) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ (ρ : ℝ) (θ : Angle) (z : Node → Point),
    r < ρ ∧ ρ < radius ∧ OrderedDomain θ ∧
    AnchorAgreement z θ ∧ CoreRods z ρ

def CandidateReductionImpossible : Prop :=
  ∀ (centers : Fin 11 → Point) (r : ℝ),
    CandidateReduction centers r → ¬ r < radius

theorem candidate_reduction_impossible (h : CandidateLowerGoal) :
    CandidateReductionImpossible := by
  intro centers r hred hsmall
  obtain ⟨hr, ρ, θ, z, hltρ, hρ, hθ, hz, hrods⟩ := hred
  have hlower := h θ z ρ hθ hz (le_trans hr (le_of_lt hltρ)) hrods
  exact (not_lt_of_ge hlower) hρ

/-! `residualCase` is intentionally a parameter.  It will be instantiated by
the exact 54-type forest once its finite case semantics are connected.  This
keeps the reusable composition theorem independent of the representation of
those cases. -/

def NoncandidateExclusionGoal
    (residualCase : Residual.ResidualInput.CaseKey → (Fin 11 → Point) → ℝ → Prop) : Prop :=
  ∀ (k : Fin 54) (centers : Fin 11 → Point) (ρ : ℝ),
    0 ≤ ρ → ρ < radius →
      residualCase (Residual.ResidualInput.residualTypes k) centers ρ → False

def NoncandidateLowerGoal
    (residualCase : Residual.ResidualInput.CaseKey → (Fin 11 → Point) → ℝ → Prop) : Prop :=
  ∀ (k : Fin 54) (centers : Fin 11 → Point) (ρ : ℝ),
    0 ≤ ρ → residualCase (Residual.ResidualInput.residualTypes k) centers ρ → tPlus ≤ ρ^2

/-! The graph-energy certificates used for the 53 ordinary types and the
10-wheel enter the common target through this small exact lemma. -/

theorem graph_energy_lower
    {E V : Type*} [Fintype E]
    (edges : E → V × V) (weights : E → ℝ) (z : V → Point) (ρ : ℝ)
    (hweights : ∀ e, 0 ≤ weights e)
    (hsum : ∑ e, weights e = 1)
    (hρ : 0 ≤ ρ)
    (hrods : ∀ e, length (vsub (z (edges e).1) (z (edges e).2)) ≤ ρ)
    (hlower : tPlus ≤ weightedEnergy edges weights z) :
    tPlus ≤ ρ^2 := by
  have hsq : ∀ e, sqDist (z (edges e).1) (z (edges e).2) ≤ ρ^2 := by
    intro e
    have hs : length (vsub (z (edges e).1) (z (edges e).2)) ^ 2 =
        sqDist (z (edges e).1) (z (edges e).2) := by
      simpa [vsub, sqNorm, sqDist] using
        (length_sq (vsub (z (edges e).1) (z (edges e).2)))
    have hh := hrods e
    nlinarith [length_nonneg (vsub (z (edges e).1) (z (edges e).2))]
  exact hlower.trans (weightedEnergy_le edges weights z (ρ^2)
    hweights hsum hsq)

/-! The first, purely linear, layer of the residual-topology proof.  Each
external Farkas row is an instance of this theorem; Lean supplies the finite
sum and nonnegative-multiplier semantics without importing the forest. -/

theorem farkas_gap_contradiction
    {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]
    (A : J → I → ℝ) (b : J → ℝ) (g : I → ℝ) (μ : J → ℝ)
    (hg : ∀ i, 0 ≤ g i)
    (hgap : ∑ i, g i = 2 * Real.pi)
    (hconstraints : ∀ j, (∑ i, A j i * g i) < b j)
    (hμ : ∀ j, 0 ≤ μ j)
    (hdual : ∀ i, 1 ≤ ∑ j, μ j * A j i)
    (hstrict : ∑ j, μ j * b j < 2 * Real.pi) : False := by
  have hnotall : ¬ (∀ j, μ j = 0) := by
    intro hz
    let i₀ : I := Classical.choice (inferInstance : Nonempty I)
    have hi := hdual i₀
    simp [hz] at hi
    norm_num at hi
  obtain ⟨j₀, hj₀⟩ : ∃ j, 0 < μ j := by
    obtain ⟨j, hj⟩ := not_forall.mp hnotall
    exact ⟨j, lt_of_le_of_ne (hμ j) (Ne.symm hj)⟩
  have hweighted :
      (∑ j, μ j * (∑ i, A j i * g i)) < ∑ j, μ j * b j := by
    apply Finset.sum_lt_sum
    · intro j hj
      exact mul_le_mul_of_nonneg_left (le_of_lt (hconstraints j)) (hμ j)
    · exact ⟨j₀, Finset.mem_univ _,
        mul_lt_mul_of_pos_left (hconstraints j₀) hj₀⟩
  have hdual_sum :
      (∑ i, g i) ≤ ∑ i, (∑ j, μ j * A j i) * g i := by
    apply Finset.sum_le_sum
    intro i hi
    simpa using mul_le_mul_of_nonneg_right (hdual i) (hg i)
  have hswap :
      (∑ i, (∑ j, μ j * A j i) * g i) =
        ∑ j, μ j * (∑ i, A j i * g i) := by
    calc
      _ = ∑ i, ∑ j, (μ j * A j i) * g i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_mul]
      _ = ∑ j, ∑ i, (μ j * A j i) * g i := by
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
  have : (2 * Real.pi : ℝ) < 2 * Real.pi := by
    calc
      2 * Real.pi = ∑ i, g i := hgap.symm
      _ ≤ ∑ i, (∑ j, μ j * A j i) * g i := hdual_sum
      _ = ∑ j, μ j * (∑ i, A j i * g i) := hswap
      _ < ∑ j, μ j * b j := hweighted
      _ < 2 * Real.pi := hstrict
  exact (lt_irrefl _ this)

theorem noncandidate_exclusion_of_lower
    (residualCase : Residual.ResidualInput.CaseKey → (Fin 11 → Point) → ℝ → Prop)
    (h : NoncandidateLowerGoal residualCase) :
    NoncandidateExclusionGoal residualCase := by
  intro k centers ρ hρ hsmall hcase
  have hsq : ρ^2 < radius^2 := by nlinarith
  have hlower := h k centers ρ hρ hcase
  nlinarith [radius_sq_lt_tPlus]

def ClassificationGoal
    (residualCase : Residual.ResidualInput.CaseKey → (Fin 11 → Point) → ℝ → Prop) : Prop :=
  ∀ (centers : Fin 11 → Point) (r : ℝ), covers 11 centers r → r < radius →
    CandidateReduction centers r ∨
      ∃ (ρ : ℝ) (k : Fin 54),
        0 ≤ ρ ∧ r < ρ ∧ ρ < radius ∧
          residualCase (Residual.ResidualInput.residualTypes k) centers ρ

def GlobalLowerGoal : Prop := ∀ r, feasible 11 r → radius ≤ r

/-! New work targets these fixed predicates. The parameterized wrappers below
remain reusable lemmas, not a license to choose an empty residual model. -/
def ConcreteNoncandidateLowerGoal : Prop :=
  NoncandidateLowerGoal Residual.ResidualGeometry.residualCase

def ConcreteClassificationGoal : Prop :=
  ClassificationGoal Residual.ResidualGeometry.residualCase

/-! One object for the lower-bound handoff. Its fields are semantic facts
whose finite witnesses remain in the external exact certificate package. -/

structure ExactLowerFacts
    (residualCase : Residual.ResidualInput.CaseKey → (Fin 11 → Point) → ℝ → Prop) where
  candidate : DiskCovering.N11.Lower.Candidate.ExactCandidateFacts
  noncandidate : NoncandidateLowerGoal residualCase
  classification : ClassificationGoal residualCase

theorem global_lower_of_parts
    (residualCase : Residual.ResidualInput.CaseKey → (Fin 11 → Point) → ℝ → Prop)
    (candidate : CandidateLowerGoal)
    (exclude : NoncandidateExclusionGoal residualCase)
    (classify : ClassificationGoal residualCase) :
    GlobalLowerGoal := by
  intro r hfeasible
  by_contra hnot
  have hsmall : r < radius := lt_of_not_ge hnot
  obtain ⟨centers, hcover⟩ := hfeasible
  obtain hcandidate | hresidual := classify centers r hcover hsmall
  · exact (candidate_reduction_impossible candidate centers r hcandidate) hsmall
  · obtain ⟨ρ, k, hρ0, hltρ, hρ, hcase⟩ := hresidual
    exact exclude k centers ρ hρ0 hρ hcase

theorem global_lower_of_exact_facts
    (residualCase : Residual.ResidualInput.CaseKey → (Fin 11 → Point) → ℝ → Prop)
    (h : ExactLowerFacts residualCase) : GlobalLowerGoal := by
  exact global_lower_of_parts residualCase
    (DiskCovering.N11.Lower.Candidate.candidate_lower_of_exact_facts h.candidate)
    (noncandidate_exclusion_of_lower residualCase h.noncandidate)
    h.classification

theorem global_lower_of_concrete_parts
    (candidate : CandidateLowerGoal)
    (noncandidate : ConcreteNoncandidateLowerGoal)
    (classify : ConcreteClassificationGoal) : GlobalLowerGoal :=
  global_lower_of_parts Residual.ResidualGeometry.residualCase candidate
    (noncandidate_exclusion_of_lower Residual.ResidualGeometry.residualCase noncandidate) classify

end
end DiskCovering.N11.Lower.Classification.LowerTargets

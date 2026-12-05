module

public import DiskCovering.N16.Lower.Candidate.ResponseBounds
public import DiskCovering.N16.Root.Interface

@[expose] public section

/-! The exact same-root harmonic extension on the original 54-rod graph.
Integer arithmetic, rational conversion, and universal graph semantics have
separate providers. No actual coefficient table is expanded in these proofs. -/

namespace DiskCovering.N16.Candidate.Extension

open DiskCovering.N16.Classification

open DiskCovering.N16.Root

open scoped BigOperators Matrix
open Candidate

noncomputable section

attribute [local irreducible] Candidate.Input.proposedWeights
  Candidate.Input.inverseProposal Candidate.Input.responseProposal Root.StressModel.weights

abbrev freeLaplacian (w : Edge → ℝ) :=
  DiskCovering.DirichletResponse.freeLaplacian (a := 12) (f := 26) Candidate.Input.edges w

abbrev boundaryBlock (w : Edge → ℝ) :=
  DiskCovering.DirichletResponse.boundaryBlock (a := 12) (f := 26) Candidate.Input.edges w

def proposalWeights (e : Edge) : ℝ := (Candidate.Input.proposedWeights e : ℝ)
def proposalInverse : Matrix (Fin 26) (Fin 26) ℝ := Candidate.Certificate.actual.inverse.map ((↑) : ℚ → ℝ)
def proposalResponse : Matrix (Fin 26) Anchor ℝ := Candidate.Certificate.actual.response.map ((↑) : ℚ → ℝ)

/-- The inverse is formed only for the exact root weights. The proposal is
used to bound it and is never substituted for the exact solution. -/
def actualResponse : Matrix (Fin 26) Anchor ℝ :=
  HarmonicResponse.response (freeLaplacian Root.StressModel.weights)
    (boundaryBlock Root.StressModel.weights)

abbrev fullResponse (T : Matrix (Fin 26) Anchor ℝ) := DiskCovering.DirichletResponse.fullResponse T
abbrev realizationFor (T : Matrix (Fin 26) Anchor ℝ) := DiskCovering.DirichletResponse.realization T
def realization (θ : Angle) : Node → Point := realizationFor actualResponse θ

private theorem no_loops : ∀ e : Edge, (Candidate.Input.edges e).1 ≠
    (Candidate.Input.edges e).2 := by decide +kernel

private theorem rational_entry_binding (es : Edge → Node × Node) (w : Edge → ℚ)
    (hne : ∀ e, (es e).1 ≠ (es e).2) (u v : Node) :
    Candidate.Certificate.laplacianEntry es w u v = DiskCovering.DirichletResponse.laplacian es w u v := by
  by_cases huv : u = v
  · subst v
    simp only [Candidate.Certificate.laplacianEntry, beq_self_eq_true, ↓reduceIte, DiskCovering.DirichletResponse.laplacian]
    apply Finset.sum_congr rfl
    intro e _
    have h := hne e
    by_cases hs : (es e).1 = u <;> by_cases ht : (es e).2 = u <;>
      simp_all [Candidate.Certificate.incident, DiskCovering.DirichletResponse.incidence]
  · simp only [Candidate.Certificate.laplacianEntry, beq_iff_eq, ite_eq_right huv, DiskCovering.DirichletResponse.laplacian]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro e _
    have h := hne e
    by_cases hs : (es e).1 = u <;> by_cases ht : (es e).2 = u <;>
      by_cases hs' : (es e).1 = v <;> by_cases ht' : (es e).2 = v <;>
        simp_all [Candidate.Certificate.joins, DiskCovering.DirichletResponse.incidence]

private theorem proposal_laplacian_binding :
    DiskCovering.DirichletResponse.laplacian Candidate.Input.edges proposalWeights =
      (fun u v => (Candidate.Certificate.laplacianEntry Candidate.Certificate.actual.edges Candidate.Certificate.actual.weights u v : ℝ)) := by
  change DiskCovering.DirichletResponse.laplacian Candidate.Input.edges
    (fun e => (Candidate.Input.proposedWeights e : ℝ)) = _
  rw [DiskCovering.DirichletResponse.laplacian_ratCast]
  ext u v
  change ((DiskCovering.DirichletResponse.laplacian Candidate.Input.edges
    Candidate.Input.proposedWeights u v : ℚ) : ℝ) = _
  rw [← rational_entry_binding Candidate.Input.edges Candidate.Input.proposedWeights no_loops]
  rfl

theorem proposal_free_binding : freeLaplacian proposalWeights =
    (Candidate.Certificate.freeLaplacian Candidate.Certificate.actual).map ((↑) : ℚ → ℝ) := by
  ext i j
  exact congrFun (congrFun proposal_laplacian_binding (Fin.natAdd 12 i)) (Fin.natAdd 12 j)

theorem proposal_boundary_binding : boundaryBlock proposalWeights =
    (Candidate.ResponseBounds.boundaryBlock Candidate.Certificate.actual).map ((↑) : ℚ → ℝ) := by
  ext i j
  exact congrFun (congrFun proposal_laplacian_binding (Fin.natAdd 12 i)) (Fin.castAdd 26 j)

private theorem cast_inverse_residual (cert : Candidate.Certificate) :
    (Candidate.ResponseBounds.inverseResidualMatrix cert).map ((↑) : ℚ → ℝ) =
      1 - cert.inverse.map ((↑) : ℚ → ℝ) *
        (Candidate.Certificate.freeLaplacian cert).map ((↑) : ℚ → ℝ) := by
  ext i j
  by_cases hij : i = j <;>
    simp [Candidate.ResponseBounds.inverseResidualMatrix, Matrix.mul_apply, hij]

private theorem cast_response_residual (cert : Candidate.Certificate) :
    (Candidate.ResponseBounds.responseResidualMatrix cert).map ((↑) : ℚ → ℝ) =
      (Candidate.Certificate.freeLaplacian cert).map ((↑) : ℚ → ℝ) *
        cert.response.map ((↑) : ℚ → ℝ) +
      (Candidate.ResponseBounds.boundaryBlock cert).map ((↑) : ℚ → ℝ) := by
  ext i j
  simp [Candidate.ResponseBounds.responseResidualMatrix, Matrix.mul_apply]

theorem actual_response_bounds (root : Root.RootFiniteFacts) :
    IsUnit (freeLaplacian Root.StressModel.weights) ∧
      HarmonicResponse.rowNorm (actualResponse - proposalResponse) ≤ (1/10^20 : ℝ) := by
  have hw (e : Edge) : |Root.StressModel.weights e - proposalWeights e| ≤ (1/10^35 : ℝ) := by
    have h := root.weight_enclosure e
    norm_num [proposalWeights, Candidate.Input.weightDelta] at h ⊢
    exact h
  have hresA : HarmonicResponse.rowNorm
      (1 - proposalInverse * freeLaplacian proposalWeights) ≤ (1/10^30 : ℝ) := by
    rw [proposal_free_binding]
    change HarmonicResponse.rowNorm
      (1 - Candidate.Certificate.actual.inverse.map ((↑) : ℚ → ℝ) *
        (Candidate.Certificate.freeLaplacian Candidate.Certificate.actual).map ((↑) : ℚ → ℝ)) ≤ _
    rw [← cast_inverse_residual]
    exact Candidate.ResponseBounds.inverse_residual_bound
  have hresT : HarmonicResponse.rowNorm
      (freeLaplacian proposalWeights * proposalResponse + boundaryBlock proposalWeights) ≤
        (1/10^30 : ℝ) := by
    rw [proposal_free_binding, proposal_boundary_binding]
    change HarmonicResponse.rowNorm
      ((Candidate.Certificate.freeLaplacian Candidate.Certificate.actual).map ((↑) : ℚ → ℝ) *
        Candidate.Certificate.actual.response.map ((↑) : ℚ → ℝ) +
        (Candidate.ResponseBounds.boundaryBlock Candidate.Certificate.actual).map ((↑) : ℚ → ℝ)) ≤ _
    rw [← cast_response_residual]
    exact Candidate.ResponseBounds.response_residual_bound
  apply DiskCovering.DirichletResponse.response_bound Candidate.Input.edges Root.StressModel.weights proposalWeights
    proposalInverse proposalResponse (1/10^35) 200 (1/10^30) (1/10^30) (1/10^20)
    (by norm_num) hw Candidate.ResponseBounds.inverse_bound hresA hresT (by norm_num)
  have hT : HarmonicResponse.rowNorm proposalResponse ≤ (1 : ℝ) := Candidate.ResponseBounds.response_bound
  have hpos : (0 : ℝ) ≤ 200 / (1 - (1/10^30 + 200 * (108 * (1/10^35)))) := by
    norm_num
  have hcard : (2 * Fintype.card (Fin 54) : ℝ) = 108 := by norm_num
  rw [hcard]
  calc
    _ ≤ (200 : ℝ) / (1 - (1/10^30 + 200 * (108 * (1/10^35)))) *
        (1/10^30 + 108 * (1/10^35) + 108 * (1/10^35)) :=
      mul_le_mul_of_nonneg_left (by nlinarith [hT]) hpos
    _ ≤ 1/10^20 := by norm_num

theorem actual_response_equation (root : Root.RootFiniteFacts) :
    freeLaplacian Root.StressModel.weights * actualResponse +
      boundaryBlock Root.StressModel.weights = 0 :=
  HarmonicResponse.response_equation _ _ (actual_response_bounds root).1

theorem actual_response_row_sum (root : Root.RootFiniteFacts) :
    ∀ i, ∑ j, actualResponse i j = 1 :=
  DiskCovering.DirichletResponse.response_row_sum _ _ _ (actual_response_bounds root).1 (actual_response_equation root)

theorem actual_response_positive (root : Root.RootFiniteFacts) (i : Fin 26) (j : Anchor) :
    0 < actualResponse i j := by
  have hpq := (Candidate.ResponseBounds.witnessFacts_actual.2.2.2.2.2.1 i).2 j
  have hp : (Candidate.Input.epsilon : ℝ) < proposalResponse i j := by
    change (Candidate.Input.epsilon : ℝ) < (Candidate.Certificate.actual.response i j : ℝ)
    exact_mod_cast hpq.1
  have he := (HarmonicResponse.entry_abs_le (actualResponse - proposalResponse) i j).trans
    (actual_response_bounds root).2
  change |actualResponse i j - proposalResponse i j| ≤ (1/10^20 : ℝ) at he
  norm_num only [Candidate.Input.epsilon, Rat.cast_div, Rat.cast_pow,
    Rat.cast_natCast] at hp
  linarith [(abs_le.mp he).1]

theorem realization_anchors (θ : Angle) : AnchorAgreement (realization θ) θ := by
  intro i
  exact DiskCovering.DirichletResponse.realization_anchor actualResponse θ i

theorem realization_balance (root : Root.RootFiniteFacts) (θ : Angle)
    (v : Node) (hv : v ∉ anchorSet) :
    divergence (fun e => (Candidate.Input.edges e).1) (fun e => (Candidate.Input.edges e).2)
      (weightedForce Candidate.Input.edges Root.StressModel.weights (realization θ)) v = (0, 0) := by
  have hv12 : 12 ≤ v.val := by simpa only [mem_anchorSet_iff, not_lt] using hv
  let i : Fin 26 := ⟨v.val - 12, by have := v.isLt; omega⟩
  have hi : Fin.natAdd 12 i = v := by apply Fin.ext; dsimp [i]; omega
  rw [← hi]
  exact DiskCovering.DirichletResponse.response_balance _ _ _ (actual_response_equation root) θ i

end
end DiskCovering.N16.Candidate.Extension

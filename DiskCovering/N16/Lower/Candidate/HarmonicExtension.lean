module

public import DiskCovering.N16.Lower.Candidate.ResponseBounds
public import DiskCovering.N16.Root.Interface

@[expose] public section

/-! The exact same-root harmonic extension on the original 54-rod graph.
Integer arithmetic, rational conversion, and universal graph semantics have
separate providers. No actual coefficient table is expanded in these proofs. -/

namespace DiskCovering.N16.Lower.Candidate.Extension
open Energy.Graph (divergence weightedForce)



open DiskCovering.N16.Root

open scoped BigOperators Matrix


noncomputable section

attribute [local irreducible] DiskCovering.N16.Lower.Candidate.Input.proposedWeights
  DiskCovering.N16.Lower.Candidate.Input.inverseProposal DiskCovering.N16.Lower.Candidate.Input.responseProposal Root.StressModel.weights

abbrev freeLaplacian (w : Edge → ℝ) :=
  Energy.Harmonic.DirichletResponse.freeLaplacian (a := 12) (f := 26) DiskCovering.N16.Lower.Candidate.Input.edges w

abbrev boundaryBlock (w : Edge → ℝ) :=
  Energy.Harmonic.DirichletResponse.boundaryBlock (a := 12) (f := 26) DiskCovering.N16.Lower.Candidate.Input.edges w

def proposalWeights (e : Edge) : ℝ := (DiskCovering.N16.Lower.Candidate.Input.proposedWeights e : ℝ)
def proposalInverse : Matrix (Fin 26) (Fin 26) ℝ := DiskCovering.N16.Lower.Candidate.Certificate.actual.inverse.map ((↑) : ℚ → ℝ)
def proposalResponse : Matrix (Fin 26) Anchor ℝ := DiskCovering.N16.Lower.Candidate.Certificate.actual.response.map ((↑) : ℚ → ℝ)

/-- The inverse is formed only for the exact root weights. The proposal is
used to bound it and is never substituted for the exact solution. -/
def actualResponse : Matrix (Fin 26) Anchor ℝ :=
  Exact.Matrix.HarmonicResponse.response (freeLaplacian Root.StressModel.weights)
    (boundaryBlock Root.StressModel.weights)

abbrev fullResponse (T : Matrix (Fin 26) Anchor ℝ) := Energy.Harmonic.DirichletResponse.fullResponse T
abbrev realizationFor (T : Matrix (Fin 26) Anchor ℝ) := Energy.Harmonic.DirichletResponse.realization T
def realization (θ : Angle) : Node → Point := realizationFor actualResponse θ

private theorem no_loops : ∀ e : Edge, (DiskCovering.N16.Lower.Candidate.Input.edges e).1 ≠
    (DiskCovering.N16.Lower.Candidate.Input.edges e).2 := by decide +kernel

private theorem rational_entry_binding (es : Edge → Node × Node) (w : Edge → ℚ)
    (hne : ∀ e, (es e).1 ≠ (es e).2) (u v : Node) :
    DiskCovering.N16.Lower.Candidate.Certificate.laplacianEntry es w u v = Energy.Harmonic.DirichletResponse.laplacian es w u v := by
  by_cases huv : u = v
  · subst v
    simp only [DiskCovering.N16.Lower.Candidate.Certificate.laplacianEntry, beq_self_eq_true, ↓reduceIte, Energy.Harmonic.DirichletResponse.laplacian]
    apply Finset.sum_congr rfl
    intro e _
    have h := hne e
    by_cases hs : (es e).1 = u <;> by_cases ht : (es e).2 = u <;>
      simp_all [DiskCovering.N16.Lower.Candidate.Certificate.incident, Energy.Harmonic.DirichletResponse.incidence]
  · simp only [DiskCovering.N16.Lower.Candidate.Certificate.laplacianEntry, beq_iff_eq, ite_eq_right huv, Energy.Harmonic.DirichletResponse.laplacian]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro e _
    have h := hne e
    by_cases hs : (es e).1 = u <;> by_cases ht : (es e).2 = u <;>
      by_cases hs' : (es e).1 = v <;> by_cases ht' : (es e).2 = v <;>
        simp_all [DiskCovering.N16.Lower.Candidate.Certificate.joins, Energy.Harmonic.DirichletResponse.incidence]

private theorem proposal_laplacian_binding :
    Energy.Harmonic.DirichletResponse.laplacian DiskCovering.N16.Lower.Candidate.Input.edges proposalWeights =
      (fun u v => (DiskCovering.N16.Lower.Candidate.Certificate.laplacianEntry DiskCovering.N16.Lower.Candidate.Certificate.actual.edges DiskCovering.N16.Lower.Candidate.Certificate.actual.weights u v : ℝ)) := by
  change Energy.Harmonic.DirichletResponse.laplacian DiskCovering.N16.Lower.Candidate.Input.edges
    (fun e => (DiskCovering.N16.Lower.Candidate.Input.proposedWeights e : ℝ)) = _
  rw [Energy.Harmonic.DirichletResponse.laplacian_ratCast]
  ext u v
  change ((Energy.Harmonic.DirichletResponse.laplacian DiskCovering.N16.Lower.Candidate.Input.edges
    DiskCovering.N16.Lower.Candidate.Input.proposedWeights u v : ℚ) : ℝ) = _
  rw [← rational_entry_binding DiskCovering.N16.Lower.Candidate.Input.edges DiskCovering.N16.Lower.Candidate.Input.proposedWeights no_loops]
  rfl

theorem proposal_free_binding : freeLaplacian proposalWeights =
    (DiskCovering.N16.Lower.Candidate.Certificate.freeLaplacian DiskCovering.N16.Lower.Candidate.Certificate.actual).map ((↑) : ℚ → ℝ) := by
  ext i j
  exact congrFun (congrFun proposal_laplacian_binding (Fin.natAdd 12 i)) (Fin.natAdd 12 j)

theorem proposal_boundary_binding : boundaryBlock proposalWeights =
    (DiskCovering.N16.Lower.Candidate.ResponseBounds.boundaryBlock DiskCovering.N16.Lower.Candidate.Certificate.actual).map ((↑) : ℚ → ℝ) := by
  ext i j
  exact congrFun (congrFun proposal_laplacian_binding (Fin.natAdd 12 i)) (Fin.castAdd 26 j)

private theorem cast_inverse_residual (cert : DiskCovering.N16.Lower.Candidate.Certificate) :
    (DiskCovering.N16.Lower.Candidate.ResponseBounds.inverseResidualMatrix cert).map ((↑) : ℚ → ℝ) =
      1 - cert.inverse.map ((↑) : ℚ → ℝ) *
        (DiskCovering.N16.Lower.Candidate.Certificate.freeLaplacian cert).map ((↑) : ℚ → ℝ) := by
  ext i j
  by_cases hij : i = j <;>
    simp [DiskCovering.N16.Lower.Candidate.ResponseBounds.inverseResidualMatrix, Matrix.mul_apply, hij]

private theorem cast_response_residual (cert : DiskCovering.N16.Lower.Candidate.Certificate) :
    (DiskCovering.N16.Lower.Candidate.ResponseBounds.responseResidualMatrix cert).map ((↑) : ℚ → ℝ) =
      (DiskCovering.N16.Lower.Candidate.Certificate.freeLaplacian cert).map ((↑) : ℚ → ℝ) *
        cert.response.map ((↑) : ℚ → ℝ) +
      (DiskCovering.N16.Lower.Candidate.ResponseBounds.boundaryBlock cert).map ((↑) : ℚ → ℝ) := by
  ext i j
  simp [DiskCovering.N16.Lower.Candidate.ResponseBounds.responseResidualMatrix, Matrix.mul_apply]

theorem actual_response_bounds (root : Root.RootFiniteFacts) :
    IsUnit (freeLaplacian Root.StressModel.weights) ∧
      Exact.Matrix.HarmonicResponse.rowNorm (actualResponse - proposalResponse) ≤ (1/10^20 : ℝ) := by
  have hw (e : Edge) : |Root.StressModel.weights e - proposalWeights e| ≤ (1/10^35 : ℝ) := by
    have h := root.weight_enclosure e
    norm_num [proposalWeights, DiskCovering.N16.Lower.Candidate.Input.weightDelta] at h ⊢
    exact h
  have hresA : Exact.Matrix.HarmonicResponse.rowNorm
      (1 - proposalInverse * freeLaplacian proposalWeights) ≤ (1/10^30 : ℝ) := by
    rw [proposal_free_binding]
    change Exact.Matrix.HarmonicResponse.rowNorm
      (1 - DiskCovering.N16.Lower.Candidate.Certificate.actual.inverse.map ((↑) : ℚ → ℝ) *
        (DiskCovering.N16.Lower.Candidate.Certificate.freeLaplacian DiskCovering.N16.Lower.Candidate.Certificate.actual).map ((↑) : ℚ → ℝ)) ≤ _
    rw [← cast_inverse_residual]
    exact DiskCovering.N16.Lower.Candidate.ResponseBounds.inverse_residual_bound
  have hresT : Exact.Matrix.HarmonicResponse.rowNorm
      (freeLaplacian proposalWeights * proposalResponse + boundaryBlock proposalWeights) ≤
        (1/10^30 : ℝ) := by
    rw [proposal_free_binding, proposal_boundary_binding]
    change Exact.Matrix.HarmonicResponse.rowNorm
      ((DiskCovering.N16.Lower.Candidate.Certificate.freeLaplacian DiskCovering.N16.Lower.Candidate.Certificate.actual).map ((↑) : ℚ → ℝ) *
        DiskCovering.N16.Lower.Candidate.Certificate.actual.response.map ((↑) : ℚ → ℝ) +
        (DiskCovering.N16.Lower.Candidate.ResponseBounds.boundaryBlock DiskCovering.N16.Lower.Candidate.Certificate.actual).map ((↑) : ℚ → ℝ)) ≤ _
    rw [← cast_response_residual]
    exact DiskCovering.N16.Lower.Candidate.ResponseBounds.response_residual_bound
  apply Energy.Harmonic.DirichletResponse.response_bound DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights proposalWeights
    proposalInverse proposalResponse (1/10^35) 200 (1/10^30) (1/10^30) (1/10^20)
    (by norm_num) hw DiskCovering.N16.Lower.Candidate.ResponseBounds.inverse_bound hresA hresT (by norm_num)
  have hT : Exact.Matrix.HarmonicResponse.rowNorm proposalResponse ≤ (1 : ℝ) := DiskCovering.N16.Lower.Candidate.ResponseBounds.response_bound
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
  Exact.Matrix.HarmonicResponse.response_equation _ _ (actual_response_bounds root).1

theorem actual_response_row_sum (root : Root.RootFiniteFacts) :
    ∀ i, ∑ j, actualResponse i j = 1 :=
  Energy.Harmonic.DirichletResponse.response_row_sum _ _ _ (actual_response_bounds root).1 (actual_response_equation root)

theorem actual_response_positive (root : Root.RootFiniteFacts) (i : Fin 26) (j : Anchor) :
    0 < actualResponse i j := by
  have hpq := (DiskCovering.N16.Lower.Candidate.ResponseBounds.witnessFacts_actual.2.2.2.2.2.1 i).2 j
  have hp : (DiskCovering.N16.Lower.Candidate.Input.epsilon : ℝ) < proposalResponse i j := by
    change (DiskCovering.N16.Lower.Candidate.Input.epsilon : ℝ) < (DiskCovering.N16.Lower.Candidate.Certificate.actual.response i j : ℝ)
    exact_mod_cast hpq.1
  have he := (Exact.Matrix.HarmonicResponse.entry_abs_le (actualResponse - proposalResponse) i j).trans
    (actual_response_bounds root).2
  change |actualResponse i j - proposalResponse i j| ≤ (1/10^20 : ℝ) at he
  norm_num only [DiskCovering.N16.Lower.Candidate.Input.epsilon, Rat.cast_div, Rat.cast_pow,
    Rat.cast_natCast] at hp
  linarith [(abs_le.mp he).1]

theorem realization_anchors (θ : Angle) : AnchorAgreement (realization θ) θ := by
  intro i
  exact Energy.Harmonic.DirichletResponse.realization_anchor actualResponse θ i

theorem realization_balance (root : Root.RootFiniteFacts) (θ : Angle)
    (v : Node) (hv : v ∉ anchorSet) :
    divergence (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).1) (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).2)
      (weightedForce DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights (realization θ)) v = (0, 0) := by
  have hv12 : 12 ≤ v.val := by simpa only [mem_anchorSet_iff, not_lt] using hv
  let i : Fin 26 := ⟨v.val - 12, by have := v.isLt; omega⟩
  have hi : Fin.natAdd 12 i = v := by apply Fin.ext; dsimp [i]; omega
  rw [← hi]
  exact Energy.Harmonic.DirichletResponse.response_balance _ _ _ (actual_response_equation root) θ i

end
end DiskCovering.N16.Lower.Candidate.Extension

module

public import DiskCovering.N14.Lower.Residual.Taylor195838
public import DiskCovering.N14.Lower.Residual.SourceConsumer
public import DiskCovering.N14.Lower.Residual.B11Coordinates
public import DiskCovering.N14.Lower.Classification.ModelInput
meta import DiskCovering.N14.Lower.Residual.Taylor195838
meta import DiskCovering.N14.Lower.Residual.SourceConsumer
meta import DiskCovering.N14.Lower.Residual.B11Coordinates
meta import DiskCovering.N14.Lower.Classification.ModelInput

@[expose] public section
namespace DiskCovering.N14.Residual.Model195838
open scoped BigOperators
open Classification ModelTransport ModelInput

theorem source_binding : ∀ k,
    let pair := ((Proposal.Model195838.actual.sourceNode (Proposal.Model195838.actual.edges k).1).val,
      (Proposal.Model195838.actual.sourceNode (Proposal.Model195838.actual.edges k).2).val)
    pair ∈ model195838.edges ∨ (pair.2,pair.1) ∈ model195838.edges := by
  exact Proposal.Model195838.source_binding

-- These are the original ear/fan subsets of actual responsibility gaps.
def masks : Fin 2 → Finset (Fin 11) := (fun i => match i.val with | 0 => {2, 3, 4} | _ => {4, 5, 6})
def bounds : Fin 2 → ℚ := (fun i => match i.val with | 0 => (mkRat (2300) 4601) | _ => (mkRat (2300) 4601))

theorem constant_binding : AffineTaylor.Model195838.actual.constant=B11Coordinates.constantRow := by
  native_decide

theorem slack_binding : AffineTaylor.Model195838.actual.slack=
    B11Coordinates.slackRow masks bounds := by native_decide

theorem direction_zero : ∀ j,
    AffineTaylor.Model195838.actual.base j+AffineTaylor.Model195838.actual.direction 0 j=
      ((j.val+1 : ℕ) : ℚ)*B11Coordinates.cap := by native_decide

theorem direction_tail : ∀ i j : Fin 10,
    AffineTaylor.Model195838.actual.direction i.succ j=
      if i.val ≤ j.val then -B11Coordinates.deficit else 0 := by native_decide

/-- The original geometric subset budgets are the only additional domain
conditions. Their derivation belongs to the actual radial-capacity geometry;
they are not assumed as fields of a pure numerical certificate. -/
theorem impossible_of_gap_budgets {rho : ℝ} {D : ActualBoundaryData rho}
    (R : FullModelRealization D model195838) (hrho : rho < radiusMajorant)
    (hbudget : ∀ k, (∑ i ∈ masks k, BoundaryPhase.gap 11 R.turn i) ≤
      ((masks k).card : ℝ)*(B11Coordinates.cap : ℝ)-
        (B11Coordinates.deficit : ℝ)*(bounds k : ℝ)) : False := by
  let g := BoundaryPhase.gap 11 R.turn
  let a := B11Coordinates.alpha g
  let y := B11Coordinates.homogenize a
  have ha := B11Coordinates.alpha_domain g (fun i => (R.gap_domain i).1)
    (fun i => (R.gap_domain i).2) (BoundaryPhase.sum_gap_of_period R.turn_period)
  have hy : ∀ i, 0 ≤ y i := by
    intro i
    refine Fin.cases (by norm_num [y,B11Coordinates.homogenize]) (fun j => ?_) i
    exact ha.1 j.castSucc
  have hnormal : PhaseBudget.linear AffineTaylor.Model195838.actual.constant y=1 := by
    rw [constant_binding]
    exact B11Coordinates.constant_linear a
  have hcuts : ∀ k, (bounds k : ℝ) ≤ ∑ i ∈ masks k, a i := by
    intro k
    exact B11Coordinates.cut_from_gap_budget g (masks k) (bounds k) (hbudget k)
  have hslack : ∀ l, 0 ≤ PhaseBudget.linear (AffineTaylor.Model195838.actual.slack l) y := by
    rw [slack_binding]
    exact B11Coordinates.slacks_nonneg masks bounds a ha.1 ha.2.1 ha.2.2 hcuts
  have ht (j : Fin 10) : AffineTaylor.angle AffineTaylor.Model195838.actual y j=
      2*Real.pi*R.turn (j.val+1) := by
    rw [B11Coordinates.affine_angle _ direction_zero direction_tail]
    rw [← B11Coordinates.prefix_reconstruct g j]
    have hp := BoundaryPhase.prefix_gap 11 R.turn (j.val+1) (by omega)
    rw [hp,R.turn_zero,sub_zero]
  have hT := AffineTaylor.Model195838.whole_closed_domain y hy hnormal hslack
  have hP := B11Polynomial.Model195838.whole_closed_domain y hslack
  have hmatrix := B11Polynomial.restore_constant B11Polynomial.Model195838.actual
    (1/1000+1/10^15) y (by simp [y,B11Coordinates.homogenize])
  change GramDomination.quad (fun i j => (AffineTaylor.Model195838.actual.lower i j : ℝ)) y=
    B11Polynomial.evaluate B11Polynomial.Model195838.actual y+((1/1000+1/10^15 : ℚ) : ℝ) at hmatrix
  rw [hmatrix] at hT
  have he := SourceConsumer.energy_eq Proposal.Model195838.actual
    ProposalFourier.Model195838.actual ProposalFourier.Model195838.actual_check model195838 R
    (AffineTaylor.angle AffineTaylor.Model195838.actual y) ht
  apply SourceConsumer.excludes Proposal.Model195838.actual Proposal.Model195838.actual_check
    model195838 source_binding Proposal.Model195838.anchor_binding R hrho
  rw [he]
  change (83/250 : ℝ)^2+(Proposal.errorBudget : ℝ) ≤
    CosinePolynomial.evaluate (fun k j => (AffineTaylor.Model195838.actual.frequency k j : ℝ))
      (fun k => (AffineTaylor.Model195838.actual.coefficient k : ℝ))
        (AffineTaylor.angle AffineTaylor.Model195838.actual y)
  norm_num [Proposal.errorBudget] at hT ⊢
  linarith

end DiskCovering.N14.Residual.Model195838

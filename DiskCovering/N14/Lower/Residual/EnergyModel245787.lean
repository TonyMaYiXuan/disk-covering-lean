module

public import DiskCovering.N14.Lower.Residual.Taylor245787
public import DiskCovering.N14.Lower.Residual.SourceConsumer
public import DiskCovering.N14.Lower.Residual.B11Coordinates
public import DiskCovering.N14.Lower.Classification.ModelInput
meta import DiskCovering.N14.Lower.Residual.Taylor245787
meta import DiskCovering.N14.Lower.Residual.SourceConsumer
meta import DiskCovering.N14.Lower.Residual.B11Coordinates
meta import DiskCovering.N14.Lower.Classification.ModelInput

@[expose] public section
namespace DiskCovering.N14.Lower.Residual.Model245787
open scoped BigOperators
open DiskCovering.N14.Lower.Classification Classification.ModelTransport Classification.ModelInput

theorem source_binding : ∀ k,
    let pair := ((Proposal.Model245787.actual.sourceNode (Proposal.Model245787.actual.edges k).1).val,
      (Proposal.Model245787.actual.sourceNode (Proposal.Model245787.actual.edges k).2).val)
    pair ∈ model245787.edges ∨ (pair.2,pair.1) ∈ model245787.edges := by
  exact Proposal.Model245787.source_binding

-- These are the original ear/fan subsets of actual responsibility gaps.
def masks : Fin 2 → Finset (Fin 11) := (fun i => match i.val with | 0 => {2, 3, 4, 5, 6} | _ => {6, 7, 8, 9, 10})
def bounds : Fin 2 → ℚ := (fun i => match i.val with | 0 => (mkRat (1735) 4601) | _ => (mkRat (1735) 4601))

theorem constant_binding : AffineTaylor.Model245787.actual.constant=DiskCovering.N14.Lower.Residual.B11Coordinates.constantRow := by
  native_decide

theorem slack_binding : AffineTaylor.Model245787.actual.slack=
    DiskCovering.N14.Lower.Residual.B11Coordinates.slackRow masks bounds := by native_decide

theorem direction_zero : ∀ j,
    AffineTaylor.Model245787.actual.base j+AffineTaylor.Model245787.actual.direction 0 j=
      ((j.val+1 : ℕ) : ℚ)*DiskCovering.N14.Lower.Residual.B11Coordinates.cap := by native_decide

theorem direction_tail : ∀ i j : Fin 10,
    AffineTaylor.Model245787.actual.direction i.succ j=
      if i.val ≤ j.val then -DiskCovering.N14.Lower.Residual.B11Coordinates.deficit else 0 := by native_decide

/-- The original geometric subset budgets are the only additional domain
conditions. Their derivation belongs to the actual radial-capacity geometry;
they are not assumed as fields of a pure numerical certificate. -/
theorem impossible_of_gap_budgets {rho : ℝ} {D : ActualBoundaryData rho}
    (R : FullModelRealization D model245787) (hrho : rho < radiusMajorant)
    (hbudget : ∀ k, (∑ i ∈ masks k, Geometry.Radial.BoundaryPhase.gap 11 R.turn i) ≤
      ((masks k).card : ℝ)*(DiskCovering.N14.Lower.Residual.B11Coordinates.cap : ℝ)-
        (DiskCovering.N14.Lower.Residual.B11Coordinates.deficit : ℝ)*(bounds k : ℝ)) : False := by
  let g := Geometry.Radial.BoundaryPhase.gap 11 R.turn
  let a := DiskCovering.N14.Lower.Residual.B11Coordinates.alpha g
  let y := DiskCovering.N14.Lower.Residual.B11Coordinates.homogenize a
  have ha := DiskCovering.N14.Lower.Residual.B11Coordinates.alpha_domain g (fun i => (R.gap_domain i).1)
    (fun i => (R.gap_domain i).2) (Geometry.Radial.BoundaryPhase.sum_gap_of_period R.turn_period)
  have hy : ∀ i, 0 ≤ y i := by
    intro i
    refine Fin.cases (by norm_num [y,DiskCovering.N14.Lower.Residual.B11Coordinates.homogenize]) (fun j => ?_) i
    exact ha.1 j.castSucc
  have hnormal : DiskCovering.N14.Lower.Residual.PhaseBudget.linear AffineTaylor.Model245787.actual.constant y=1 := by
    rw [constant_binding]
    exact DiskCovering.N14.Lower.Residual.B11Coordinates.constant_linear a
  have hcuts : ∀ k, (bounds k : ℝ) ≤ ∑ i ∈ masks k, a i := by
    intro k
    exact DiskCovering.N14.Lower.Residual.B11Coordinates.cut_from_gap_budget g (masks k) (bounds k) (hbudget k)
  have hslack : ∀ l, 0 ≤ DiskCovering.N14.Lower.Residual.PhaseBudget.linear (AffineTaylor.Model245787.actual.slack l) y := by
    rw [slack_binding]
    exact DiskCovering.N14.Lower.Residual.B11Coordinates.slacks_nonneg masks bounds a ha.1 ha.2.1 ha.2.2 hcuts
  have ht (j : Fin 10) : DiskCovering.N14.Lower.Residual.AffineTaylor.angle AffineTaylor.Model245787.actual y j=
      2*Real.pi*R.turn (j.val+1) := by
    rw [DiskCovering.N14.Lower.Residual.B11Coordinates.affine_angle _ direction_zero direction_tail]
    rw [← DiskCovering.N14.Lower.Residual.B11Coordinates.prefix_reconstruct g j]
    have hp := Geometry.Radial.BoundaryPhase.prefix_gap 11 R.turn (j.val+1) (by omega)
    rw [hp,R.turn_zero,sub_zero]
  have hT := AffineTaylor.Model245787.whole_closed_domain y hy hnormal hslack
  have hP := B11Polynomial.Model245787.whole_closed_domain y hslack
  have hmatrix := DiskCovering.N14.Lower.Residual.B11Polynomial.restore_constant B11Polynomial.Model245787.actual
    (1/1000+1/10^15) y (by simp [y,DiskCovering.N14.Lower.Residual.B11Coordinates.homogenize])
  change DiskCovering.Energy.Graph.GramDomination.quad (fun i j => (AffineTaylor.Model245787.actual.lower i j : ℝ)) y=
    DiskCovering.N14.Lower.Residual.B11Polynomial.evaluate B11Polynomial.Model245787.actual y+((1/1000+1/10^15 : ℚ) : ℝ) at hmatrix
  rw [hmatrix] at hT
  have he := DiskCovering.N14.Lower.Residual.SourceConsumer.energy_eq Proposal.Model245787.actual
    ProposalFourier.Model245787.actual ProposalFourier.Model245787.actual_check model245787 R
    (DiskCovering.N14.Lower.Residual.AffineTaylor.angle AffineTaylor.Model245787.actual y) ht
  apply DiskCovering.N14.Lower.Residual.SourceConsumer.excludes Proposal.Model245787.actual Proposal.Model245787.actual_check
    model245787 source_binding Proposal.Model245787.anchor_binding R hrho
  rw [he]
  change (83/250 : ℝ)^2+(DiskCovering.N14.Lower.Residual.Proposal.errorBudget : ℝ) ≤
    DiskCovering.Energy.Analytic.CosinePolynomial.evaluate (fun k j => (AffineTaylor.Model245787.actual.frequency k j : ℝ))
      (fun k => (AffineTaylor.Model245787.actual.coefficient k : ℝ))
        (DiskCovering.N14.Lower.Residual.AffineTaylor.angle AffineTaylor.Model245787.actual y)
  norm_num [DiskCovering.N14.Lower.Residual.Proposal.errorBudget] at hT ⊢
  linarith

end DiskCovering.N14.Lower.Residual.Model245787

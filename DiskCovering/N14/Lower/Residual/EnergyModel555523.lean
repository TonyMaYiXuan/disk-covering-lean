module

public import DiskCovering.N14.Lower.Residual.Taylor555523
public import DiskCovering.N14.Lower.Residual.SourceConsumer
public import DiskCovering.N14.Lower.Residual.B10Coordinates
public import DiskCovering.N14.Lower.Classification.ModelInput
meta import DiskCovering.N14.Lower.Residual.Taylor555523
meta import DiskCovering.N14.Lower.Residual.SourceConsumer
meta import DiskCovering.N14.Lower.Residual.B10Coordinates
meta import DiskCovering.N14.Lower.Classification.ModelInput

@[expose] public section
namespace DiskCovering.N14.Residual.Model555523
open scoped BigOperators
open Classification ModelTransport ModelInput

theorem source_binding : ∀ k,
    let pair := ((Proposal.Model555523.actual.sourceNode (Proposal.Model555523.actual.edges k).1).val,
      (Proposal.Model555523.actual.sourceNode (Proposal.Model555523.actual.edges k).2).val)
    pair ∈ model555523.edges ∨ (pair.2,pair.1) ∈ model555523.edges := by
  exact Proposal.Model555523.source_binding

theorem direction_binding : ∀ (i : Fin 10) (j : Fin 9),
    AffineTaylor.Model555523.actual.base j+AffineTaylor.Model555523.actual.direction i j =
      ((j.val+1 : ℕ) : ℚ)*Candidate.AngleSimplex.cap-
        if i.val<j.val+1 then Candidate.AngleSimplex.slack else 0 := by
  native_decide

theorem constant_binding : AffineTaylor.Model555523.actual.constant=(fun _ => 1) := by
  native_decide

theorem slack_binding : AffineTaylor.Model555523.actual.slack=
    (fun i j : Fin 10 => if i=j then 1 else 0) := by native_decide

/-- The same complete real model, with all original shared nodes, is
impossible on the entire closed ten-gap domain. -/
theorem impossible {rho : ℝ} {D : ActualBoundaryData rho}
    (R : FullModelRealization D model555523) (hrho : rho < radiusMajorant) : False := by
  let g := BoundaryPhase.gap 10 R.turn
  let x := Candidate.AngleSimplex.ofGaps g
  have hx := Candidate.AngleSimplex.ofGaps_mem g
    (fun i => (R.gap_domain i).2) (BoundaryPhase.sum_gap_of_period R.turn_period)
  have hnormal : PhaseBudget.linear AffineTaylor.Model555523.actual.constant x=1 := by
    rw [constant_binding]
    simpa [PhaseBudget.linear] using hx.2
  have hslack : ∀ l, 0 ≤ PhaseBudget.linear (AffineTaylor.Model555523.actual.slack l) x := by
    rw [slack_binding]
    intro l
    simpa [PhaseBudget.linear,apply_ite] using hx.1 l
  have ht (j : Fin 9) : AffineTaylor.angle AffineTaylor.Model555523.actual x j=
      2*Real.pi*R.turn (j.val+1) := by
    rw [B10Coordinates.affine_angle _ direction_binding x hx.2 j,
      Candidate.AngleSimplex.ofGaps_angle]
    have hp := BoundaryPhase.prefix_gap 10 R.turn (j.val+1) (by omega)
    have hindex : (fun i : Fin 10 => if i<j.succ then g i else 0) =
        (fun i : Fin 10 => if i.val<j.val+1 then BoundaryPhase.gap 10 R.turn i else 0) := rfl
    rw [hindex,hp,R.turn_zero,sub_zero]
  have hT := AffineTaylor.Model555523.whole_closed_domain x hx.1 hnormal hslack
  have hP := B10Simplex.Model555523.whole_simplex x hx.1 hx.2
  have hmatrix : GramDomination.quad
      (fun i j => (AffineTaylor.Model555523.actual.lower i j : ℝ)) x =
      QuadraticSimplexAverage.evaluate
        (fun i j => (B10Simplex.coefficient B10Simplex.Model555523.actual i j : ℝ)) x := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change (B10Simplex.coefficient B10Simplex.Model555523.actual i j : ℝ)*x i*x j=
      x i*x j*(B10Simplex.coefficient B10Simplex.Model555523.actual i j : ℝ)
    ring
  rw [hmatrix] at hT
  have he := SourceConsumer.energy_eq Proposal.Model555523.actual
    ProposalFourier.Model555523.actual ProposalFourier.Model555523.actual_check model555523 R
    (AffineTaylor.angle AffineTaylor.Model555523.actual x) ht
  apply SourceConsumer.excludes Proposal.Model555523.actual Proposal.Model555523.actual_check
    model555523 source_binding Proposal.Model555523.anchor_binding R hrho
  rw [he]
  change (83/250 : ℝ)^2+(Proposal.errorBudget : ℝ) ≤
    CosinePolynomial.evaluate (fun k j => (AffineTaylor.Model555523.actual.frequency k j : ℝ))
      (fun k => (AffineTaylor.Model555523.actual.coefficient k : ℝ))
        (AffineTaylor.angle AffineTaylor.Model555523.actual x)
  norm_num [B10Simplex.margin,Proposal.errorBudget] at hP ⊢
  linarith

end DiskCovering.N14.Residual.Model555523

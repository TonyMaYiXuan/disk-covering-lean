module

public import DiskCovering.N14.Lower.Residual.ProposalFourier
public import DiskCovering.N14.Lower.Classification.ModelRealization

@[expose] public section

namespace DiskCovering.N14.Lower.Residual.SourceConsumer
open Energy.Graph (weightedEnergy)
open Geometry.Basic (length_le_of_sq_le length_vsub_swap)
open DiskCovering.N14.Lower.Classification Classification.ModelTransport

theorem energy_eq {d n e f m : ℕ} (c : DiskCovering.N14.Lower.Residual.Proposal.Certificate (d+1) n e)
    (modes : DiskCovering.N14.Lower.Residual.ProposalFourier.Modes (d+1) m) (hm : DiskCovering.N14.Lower.Residual.ProposalFourier.check modes=true)
    (M : Model (d+1) f) {rho : ℝ} {D : ActualBoundaryData rho}
    (R : FullModelRealization D M) (theta : Fin d → ℝ)
    (htheta : ∀ j, theta j=2*Real.pi*R.turn (j.val+1)) :
    weightedEnergy c.edges (fun k => (c.weight k : ℝ))
      (DiskCovering.N14.Lower.Residual.Proposal.point c (fun j => R.point j)) =
    Energy.Analytic.CosinePolynomial.evaluate (fun k j => (modes.frequency k j.succ : ℝ))
      (fun k => (DiskCovering.N14.Lower.Residual.ProposalFourier.coefficient c modes k : ℝ)) theta := by
  have hq (i : Fin (d+1)) : R.point i=
      (Real.cos ((Fin.cons 0 theta : Fin (d+1) → ℝ) i),
        Real.sin ((Fin.cons 0 theta : Fin (d+1) → ℝ) i)) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [R.anchor_phase 0]
      simp [R.turn_zero,Geometry.UnitDiskVoronoi.boundaryPoint]
    · rw [R.anchor_phase j.succ]
      simp only [Fin.cons_succ,htheta,Geometry.UnitDiskVoronoi.boundaryPoint,Fin.val_succ]
  rw [show (fun j : Fin (d+1) => R.point j) =
    (fun j => (Real.cos ((Fin.cons 0 theta : Fin (d+1) → ℝ) j),
      Real.sin ((Fin.cons 0 theta : Fin (d+1) → ℝ) j))) from funext hq]
  exact DiskCovering.N14.Lower.Residual.ProposalFourier.reduced_energy_eq c modes hm theta

/-- The original complete model supplies all retained rods to the checked
proposal. Every endpoint is read through the same source-node injection. -/
theorem excludes {b n e f : ℕ} (c : DiskCovering.N14.Lower.Residual.Proposal.Certificate b n e)
    (hc : DiskCovering.N14.Lower.Residual.Proposal.check c=true) (M : Model b f)
    (hbinding : ∀ k,
      let pair := ((c.sourceNode (c.edges k).1).val,(c.sourceNode (c.edges k).2).val)
      pair ∈ M.edges ∨ (pair.2,pair.1) ∈ M.edges)
    (hanchor : ∀ j, (c.sourceNode (c.anchor j)).val=j.val)
    {rho : ℝ} {D : ActualBoundaryData rho} (R : FullModelRealization D M)
    (hrho : rho < radiusMajorant)
    (hbarrier : (83/250 : ℝ)^2+(DiskCovering.N14.Lower.Residual.Proposal.errorBudget : ℝ) ≤
      weightedEnergy c.edges (fun k => (c.weight k : ℝ))
        (DiskCovering.N14.Lower.Residual.Proposal.point c (fun j => R.point j))) : False := by
  apply DiskCovering.N14.Lower.Residual.Proposal.excludes c hc (fun j => R.point j)
    (fun v => R.point (c.sourceNode v)) rho D.prepared.cover.1
  · have hu : radiusMajorant < (83/250 : ℝ) := by
      norm_num [radiusMajorant,radiusMajorantRat]
    exact (hrho.trans hu).le
  · intro j
    rw [R.anchor_phase]
    apply length_le_of_sq_le (by norm_num)
    rw [Geometry.UnitDiskVoronoi.boundaryPoint_sqNorm]
    norm_num
  · intro j
    rw [hanchor]
  · intro k
    rcases hbinding k with h | h
    · exact R.rods _ h
    · rw [length_vsub_swap]
      exact R.rods _ h
  · exact hbarrier

end DiskCovering.N14.Lower.Residual.SourceConsumer

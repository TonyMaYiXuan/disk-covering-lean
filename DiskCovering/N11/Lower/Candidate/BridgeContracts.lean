module

public import DiskCovering.N11.Lower.Candidate.Perturbation

@[expose] public section

/-! Public semantic boundaries for the remaining candidate work.

These definitions specify obligations; they are not proofs that the actual
root or Bernstein input satisfies them. RootHypotheses contains explicit
same-root hypotheses. ProposalDomainBounds is a continuous theorem output,
never a field of a finite numerical certificate. -/

namespace DiskCovering.N11.Lower.Candidate.CandidateBridgeContracts11
open Geometry.Basic (dot)
open Energy.Graph (divergence weightedForce)
open scoped BigOperators
open DiskCovering.N11.Lower.Candidate.CandidateSemantics11 DiskCovering.N11.Lower.Candidate.CandidatePerturbation11
noncomputable section

/-- The root layer must prove these facts for one and the same weighted
realization of the fixed graph at the fixed radius. No stationarity of the
target-variance function or identity with a harmonic response is assumed. -/
structure RootHypotheses (w : Edge → ℝ) (θstar : Angle) (zstar : Node → Point) : Prop where
  weight_pos : ∀ e, 0 < w e
  weight_sum : ∑ e, w e = 1
  weight_enclosure : ∀ e,
    |w e - DiskCovering.N11.Lower.Candidate.CandidateResponse11.weights DiskCovering.N11.Lower.Candidate.CandidateResponse11.actual e| ≤ 1/10^35
  target_enclosure : |radius^2 - (proposalSquaredRadius : ℝ)| ≤ 1/10^20
  domain : OrderedDomain θstar
  anchors : AnchorAgreement zstar θstar
  free_balance : ∀ v, v ∉ anchorSet → balancedAt w zstar v
  contacts : ∀ e, sqDist (zstar (edges e).1) (zstar (edges e).2) = radius^2
  tangent_balance : ∀ i : Anchor,
    dot (divergence (fun e => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges w zstar) (anchorNode i))
      (-Real.sin (θstar i), Real.cos (θstar i)) = 0

/-- Endpoint of the *whole* actual quadratic-Hessian/affine-rod semantics task. A finite checker
must imply this proposition, including both statements for every legal
angle. The constants refer to the same c=1/6 proposal and final true/proposal budgets used by
CandidatePerturbation11. -/
structure ProposalDomainBounds : Prop where
  curvature : ∀ θ : Angle, OrderedDomain θ → ∀ h : Fin 8 → ℝ,
    (1/10000 : ℝ) * (∑ i, h i^2) ≤
      Energy.Simplex.SimplexBernstein.quadraticForm (hessian proposalRawCoefficients θ) h
  rods : ∀ θ : Angle, OrderedDomain θ → ∀ e : Edge,
    sqDist (realization proposalResponse θ (edges e).1)
      (realization proposalResponse θ (edges e).2) ≤
        rodSquaredFactor * (proposalSquaredRadius : ℝ) - 1/1000

end
end DiskCovering.N11.Lower.Candidate.CandidateBridgeContracts11

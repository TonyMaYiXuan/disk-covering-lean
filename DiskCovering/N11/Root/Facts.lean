module

public import DiskCovering.N11.Root.Certificate
public import DiskCovering.N11.Root.Balance

@[expose] public section

/-! Semantic assembly from an exact 110-variable KKT root to the public 11C
root contract.  `RootSemanticOutput11` is an intermediate theorem output, not
the finite certificate; the connection from the finite root checks to this
type is discharged in `DiskCovering.N11.Root.Completion` and
`DiskCovering.N11.Root.Assembly`.  The assembled contract derives balance,
contacts, and tangency from the KKT equations rather than taking those
conclusions as fields.
-/

namespace DiskCovering.N11.Root.RootFacts11
open Geometry.Basic (dot)
open Energy.Graph (divergence weightedForce)

open Lower.Candidate Lower.Candidate.CandidateBridgeContracts11 DiskCovering.N11.Root.RootBalance11
noncomputable section

abbrev Node := DiskCovering.N11.Root.RootBalance11.Node
abbrev Edge := DiskCovering.N11.Root.RootBalance11.Edge
abbrev Anchor := DiskCovering.N11.Root.RootBalance11.Anchor
abbrev Angle := DiskCovering.N11.Root.RootBalance11.Angle

def shiftAngle (θ : Angle) : Angle := fun i => θ i - θ 0

/-- Cyclic angular gaps before fixing the first anchor as phase zero. -/
def cyclicGap (θ : Angle) (i : Anchor) : ℝ :=
  if h : i.val + 1 < 9 then θ ⟨i.val + 1, h⟩ - θ i
  else θ 0 + 2 * Real.pi - θ i

theorem shiftAngle_zero (θ : Angle) : shiftAngle θ 0 = 0 := by
  simp [shiftAngle]

theorem gap_shiftAngle (θ : Angle) (i : Anchor) :
    gap (shiftAngle θ) i = cyclicGap θ i := by
  by_cases h : i.val + 1 < 9
  · simp [gap, angleAt, shiftAngle, cyclicGap, h]
  · have hi : i.val = 8 := by omega
    have hi' : i = ⟨8, by omega⟩ := by
      apply Fin.ext
      exact hi
    rw [hi']
    simp [gap, angleAt, shiftAngle, cyclicGap]
    ring

/-- Intermediate semantic root data that the finite checker must eventually
construct.  This is intentionally not a serialization format. -/
structure RootSemanticOutput11 where
  kkt : KKTPoint
  fixed_anchor : kkt.z fixedAnchorNode = (-1, 0)
  radius_binding : kkt.t = radius^2
  weight_positive : ∀ e, 0 < kkt.weights e
  weight_enclosure : ∀ e,
    |kkt.weights e - Lower.Candidate.CandidateResponse11.weights Lower.Candidate.CandidateResponse11.actual e| ≤ 1/10^35
  target_enclosure : |radius^2 - (Lower.Candidate.CandidateSemantics11.proposalSquaredRadius : ℝ)| ≤ 1/10^20
  source_angle : Angle
  anchor_coordinates : ∀ i, kkt.z (anchorNode i) = circlePoint source_angle i
  gap_bounds : ∀ i, 0 ≤ cyclicGap source_angle i ∧
    cyclicGap source_angle i ≤ (Lower.Candidate.CandidateInput.gapCap : ℝ)

structure RootFacts where
  w : Edge → ℝ
  θstar : Angle
  zstar : Node → Point
  contracts : Lower.Candidate.CandidateBridgeContracts11.RootHypotheses w θstar zstar

theorem orderedDomain_of_gap_bounds (θ : Angle)
    (hgap : ∀ i, 0 ≤ cyclicGap θ i ∧
      cyclicGap θ i ≤ (Lower.Candidate.CandidateInput.gapCap : ℝ)) :
    OrderedDomain (shiftAngle θ) := by
  refine ⟨shiftAngle_zero θ, ?_⟩
  intro i
  rw [gap_shiftAngle]
  exact hgap i

noncomputable def assemble (d : RootSemanticOutput11) : RootFacts := by
  let φ : ℝ := -d.source_angle 0
  let p : KKTPoint := d.kkt.rotate φ
  let θstar : Angle := shiftAngle d.source_angle
  let zstar : Node → Point := p.z
  have hanchors : AnchorAgreement zstar θstar := by
    intro i
    change rotatePoint φ (d.kkt.z (anchorNode i)) = circlePoint θstar i
    rw [d.anchor_coordinates i]
    change rotatePoint (-d.source_angle 0)
        (Real.cos (d.source_angle i), Real.sin (d.source_angle i)) = _
    rw [rotatePoint_circlePoint]
    rfl
  have hdomain : OrderedDomain θstar := by
    exact orderedDomain_of_gap_bounds d.source_angle d.gap_bounds
  have hfree : ∀ v, v ∉ anchorSet → balancedAt d.kkt.weights zstar v := by
    intro v hv
    exact p.free_balance v hv
  have hcontacts : ∀ e, sqDist (zstar (edges e).1) (zstar (edges e).2) = radius^2 := by
    intro e
    rw [p.contacts e]
    exact d.radius_binding
  have htangent : ∀ i : Anchor,
      dot (divergence (fun e => (edges e).1) (fun e => (edges e).2)
        (weightedForce edges d.kkt.weights zstar) (anchorNode i))
        (-Real.sin (θstar i), Real.cos (θstar i)) = 0 := by
    exact p.anchor_tangent_balance θstar hanchors
  refine ⟨d.kkt.weights, θstar, zstar, ?_⟩
  refine ⟨d.weight_positive, d.kkt.weight_sum, d.weight_enclosure,
    d.target_enclosure, hdomain, hanchors, hfree, hcontacts, ?_⟩
  intro i
  simpa [zstar, p, RootBalance11.KKTPoint.weights] using htangent i

theorem assemble_contracts (d : RootSemanticOutput11) :
    Lower.Candidate.CandidateBridgeContracts11.RootHypotheses (assemble d).w
      (assemble d).θstar (assemble d).zstar :=
  (assemble d).contracts


end
end DiskCovering.N11.Root.RootFacts11

module

public import DiskCovering.N16.Root.StressModel
public import DiskCovering.Energy.Harmonic.HarmonicFlow

@[expose] public section

namespace DiskCovering.N16.Root

open scoped BigOperators
noncomputable section

structure RootFiniteFacts : Prop where
  regular : ImportRegular exactRoot
  matrix_nonzero : Root.StressModel.stationarityMatrix.det ≠ 0
  multiplier_positive : ∀ k, 0 < Root.StressModel.multipliers k
  boundary_positive : ∀ i, 0 < Root.StressModel.boundaryAlpha i ∧ Root.StressModel.boundaryAlpha i < 1
  face_positive : ∀ i j, 0 < Root.StressModel.faceAlpha i j
  root_curve_regular : 0 < deriv (fun x => F exactRoot.t x) exactRoot.R
  weight_enclosure : ∀ e : Candidate.Edge,
    |Root.StressModel.weights e-(Candidate.Input.proposedWeights e : ℝ)| ≤ (Candidate.Input.weightDelta : ℝ)
  target_enclosure : |radius^2-(Candidate.Input.proposedRadiusSquared : ℝ)| ≤ (Candidate.Input.targetDelta : ℝ)

structure GeometryFiniteFacts : Prop where
  regular : ImportRegular exactRoot
  quadrant : 0 < (pointV exactRoot).1 ∧ 0 < (pointV exactRoot).2 ∧
    0 < (pointW exactRoot).1 ∧ 0 < (pointW exactRoot).2
  successive_cross : ∀ i : Candidate.Anchor,
    0 < cross (Candidate.starAnchor i)
      (Candidate.starAnchor ⟨(i.val+1)%12,Nat.mod_lt _ (by decide)⟩)
  short_gap_dot : ∀ i : Candidate.Anchor,
    Real.cos (Candidate.Input.cap : ℝ) < dot (Candidate.starAnchor i)
      (Candidate.starAnchor ⟨(i.val+1)%12,Nat.mod_lt _ (by decide)⟩)
  cap_range : 0 < (Candidate.Input.cap : ℝ) ∧ (Candidate.Input.cap : ℝ) < Real.pi/2

def StarGeometryGoal : Prop :=
  (∀ i : Candidate.Anchor, sqNorm (Candidate.starAnchor i) = 1) ∧
  (∀ e : Candidate.Edge, sqDist (Candidate.star (Candidate.Input.edges e).1)
    (Candidate.star (Candidate.Input.edges e).2) = radius^2) ∧
  (∀ i : Candidate.Anchor, Candidate.circlePoint Candidate.starAngles i = Candidate.starAnchor i) ∧
  Candidate.OrderedDomain Candidate.starAngles

/-- Exact W1/W2 transport at the existing root, including the proposed box.
No rounded weight is substituted for Root.StressModel.weights. -/
def RootStressGoal : Prop :=
  (∀ e : Candidate.Edge, 0 < Root.StressModel.weights e) ∧
  (∑ e : Candidate.Edge, Root.StressModel.weights e = 1) ∧
  (∀ v : Candidate.Node, v.val ≥ 12 →
    divergence (fun e => (Candidate.Input.edges e).1) (fun e => (Candidate.Input.edges e).2)
      (weightedForce Candidate.Input.edges Root.StressModel.weights Candidate.star) v = (0,0)) ∧
  (∀ i : Candidate.Anchor,
    cross (Candidate.starAnchor i)
      (divergence (fun e => (Candidate.Input.edges e).1) (fun e => (Candidate.Input.edges e).2)
        (weightedForce Candidate.Input.edges Root.StressModel.weights Candidate.star) (Candidate.anchorNode i)) = 0) ∧
  (∀ e : Candidate.Edge,
    |Root.StressModel.weights e-(Candidate.Input.proposedWeights e : ℝ)| ≤
      (Candidate.Input.weightDelta : ℝ))

/-! The two stress identities still supplied by the finite root-stress
certificate are separated from `RootFiniteFacts`: root-box positivity and
enclosure are one interface, while the differentiated weight sum and free
node equations are another.  Radial balance at the twelve anchors is proved
from `boundaryAlpha` below and is not an extra certificate field. -/

structure RootBalanceFacts : Prop where
  multiplier_sum : 2*radius *
      ((∑ i : Fin 12, Root.StressModel.multipliers (Candidate.Input.boundaryOrbits i)) +
       ∑ i : Fin 10, Root.StressModel.multipliers (Candidate.Input.faceOrbits i)) = 1
  center_balance : ∀ v : Candidate.Node, v.val ≥ 12 → v.val < 28 →
    divergence (fun e => (Candidate.Input.edges e).1)
      (fun e => (Candidate.Input.edges e).2)
      (weightedForce Candidate.Input.edges Root.StressModel.weights Candidate.star) v = (0,0)

def RootGeometryTask : Prop := GeometryFiniteFacts → StarGeometryGoal
def RootStressTask : Prop := RootFiniteFacts → StarGeometryGoal → RootStressGoal

def RootGoal : Prop := RootFiniteFacts ∧ RootBalanceFacts

end
end DiskCovering.N16.Root

module

public import DiskCovering.N11.Root.Facts

@[expose] public section

/-!
Small adapters for the replacement root route.  The actual algebraic point
is the existing `candidateParameters`; no new real root or 110-variable KKT
object is introduced.  No canonical numerical source file is duplicated. -/

namespace DiskCovering.N11.Root.RootAdapter11
open Geometry.Basic (dot)
open Energy.Graph (divergence weightedForce)

open scoped BigOperators
open Lower.Candidate DiskCovering.N11.Root.RootBalance11
noncomputable section

abbrev Edge := Lower.Candidate.Edge
abbrev Node := Lower.Candidate.Node
abbrev Angle := Lower.Candidate.Angle

/-- The proposal squared radius is already close to the fixed scalar root;
this is a rational endpoint calculation, independent of any KKT system. -/
theorem actual_target_enclosure :
    |radius ^ 2 - (Lower.Candidate.CandidateSemantics11.proposalSquaredRadius : ℝ)| ≤ 1 / 10 ^ 20 := by
  have hsqlo : lower ^ 2 ≤ radius ^ 2 :=
    (sq_le_sq₀ lower_pos.le radius_positive.le).2 radius_in_interval.1
  have hupperpos : 0 ≤ upper := lower_pos.le.trans lower_lt_upper.le
  have hsqhi : radius ^ 2 ≤ upper ^ 2 :=
    (sq_le_sq₀ radius_positive.le hupperpos).2 radius_in_interval.2
  have hlo : (Lower.Candidate.CandidateSemantics11.proposalSquaredRadius : ℝ) - 1 / 10 ^ 20 ≤ lower ^ 2 := by
    norm_num [Lower.Candidate.CandidateSemantics11.proposalSquaredRadius, Lower.Candidate.CandidateWitness11.target,
      Lower.Candidate.CandidateResponse11.q, Lower.Candidate.CandidateWitness11.scale, lower, lowerNumerator, denominator]
  have hhi : upper ^ 2 ≤ (Lower.Candidate.CandidateSemantics11.proposalSquaredRadius : ℝ) + 1 / 10 ^ 20 := by
    norm_num [Lower.Candidate.CandidateSemantics11.proposalSquaredRadius, Lower.Candidate.CandidateWitness11.target,
      Lower.Candidate.CandidateResponse11.q, Lower.Candidate.CandidateWitness11.scale, upper, upperNumerator, denominator]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def force (w : Edge → ℝ) (z : Node → Point) (v : Node) : Point :=
  divergence (fun e => (edges e).1) (fun e => (edges e).2)
    (weightedForce edges w z) v

theorem force_rotate (φ : ℝ) (w : Edge → ℝ) (z : Node → Point) (v : Node) :
    force w (rotateConfiguration φ z) v = rotatePoint φ (force w z v) := by
  have hf : weightedForce edges w (rotateConfiguration φ z) =
      fun e => rotatePoint φ (weightedForce edges w z e) := by
    funext e
    exact rotate_weightedForce φ w z e
  unfold force
  rw [hf, rotate_divergence]

theorem rotatePoint_dot (φ : ℝ) (p q : Point) :
    dot (rotatePoint φ p) (rotatePoint φ q) = dot p q := by
  have he : dot (rotatePoint φ p) (rotatePoint φ q) =
      (Real.cos φ ^ 2 + Real.sin φ ^ 2) * dot p q := by
    dsimp [dot, rotatePoint]
    ring
  have htrig : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := by
    nlinarith only [Real.sin_sq_add_cos_sq φ]
  rw [he, htrig, one_mul]

theorem quarterTurn_rotatePoint (φ : ℝ) (p : Point) :
    quarterTurn (rotatePoint φ p) = rotatePoint φ (quarterTurn p) := by
  apply Prod.ext <;> dsimp [quarterTurn, rotatePoint] <;> ring

/-- Assemble the public candidate contract from the directly proved stress
and source geometry.  No circle multipliers or KKTPoint are needed. -/
noncomputable def assembleWithoutKKT
    (w : Edge → ℝ) (sourceAngle : Angle) (sourceNodes : Node → Point)
    (hpos : ∀ e, 0 < w e)
    (hsum : ∑ e, w e = 1)
    (henclosure : ∀ e,
      |w e - Lower.Candidate.CandidateResponse11.weights Lower.Candidate.CandidateResponse11.actual e| ≤ 1 / 10 ^ 35)
    (hanchors : ∀ i, sourceNodes (anchorNode i) = circlePoint sourceAngle i)
    (hgaps : ∀ i, 0 ≤ DiskCovering.N11.Root.RootFacts11.cyclicGap sourceAngle i ∧
      DiskCovering.N11.Root.RootFacts11.cyclicGap sourceAngle i ≤ (Lower.Candidate.CandidateInput.gapCap : ℝ))
    (hfree : ∀ v, v ∉ anchorSet → force w sourceNodes v = (0, 0))
    (hrods : ∀ e,
      sqDist (sourceNodes (edges e).1) (sourceNodes (edges e).2) = radius ^ 2)
    (htangent : ∀ i,
      dot (force w sourceNodes (anchorNode i))
        (quarterTurn (sourceNodes (anchorNode i))) = 0) : DiskCovering.N11.Root.RootFacts11.RootFacts := by
  let φ := -sourceAngle 0
  let θstar := DiskCovering.N11.Root.RootFacts11.shiftAngle sourceAngle
  let zstar := rotateConfiguration φ sourceNodes
  have hanch : AnchorAgreement zstar θstar := by
    intro i
    change rotatePoint (-sourceAngle 0) (sourceNodes (anchorNode i)) = circlePoint θstar i
    rw [hanchors i]
    change rotatePoint (-sourceAngle 0)
      (Real.cos (sourceAngle i), Real.sin (sourceAngle i)) = _
    rw [rotatePoint_circlePoint]
    rfl
  refine ⟨w, θstar, zstar, ?_⟩
  refine ⟨hpos, hsum, henclosure, actual_target_enclosure,
    DiskCovering.N11.Root.RootFacts11.orderedDomain_of_gap_bounds sourceAngle hgaps, hanch, ?_, ?_, ?_⟩
  · intro v hv
    change force w (rotateConfiguration φ sourceNodes) v = (0, 0)
    rw [force_rotate, hfree v hv]
    simp [rotatePoint]
  · intro e
    change sqDist (rotatePoint φ (sourceNodes (edges e).1))
      (rotatePoint φ (sourceNodes (edges e).2)) = radius ^ 2
    rw [rotatePoint_sqDist]
    exact hrods e
  · intro i
    change dot (force w zstar (anchorNode i))
      (-Real.sin (θstar i), Real.cos (θstar i)) = 0
    have htan : (-Real.sin (θstar i), Real.cos (θstar i)) =
        quarterTurn (zstar (anchorNode i)) := by
      rw [hanch i]
      rfl
    rw [htan]
    change dot (force w (rotateConfiguration φ sourceNodes) (anchorNode i))
      (quarterTurn (rotatePoint φ (sourceNodes (anchorNode i)))) = 0
    rw [force_rotate, quarterTurn_rotatePoint, rotatePoint_dot]
    exact htangent i

end
end DiskCovering.N11.Root.RootAdapter11

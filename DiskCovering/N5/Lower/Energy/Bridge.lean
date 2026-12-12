module

public import DiskCovering.N5.Lower.Energy.Network
public import DiskCovering.N5.Lower.Energy.Convexity
public import DiskCovering.N5.Lower.Candidate.Angles
public import DiskCovering.N5.Lower.Energy.Stress
public import DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
import Mathlib.Tactic

@[expose] public section

/-! Chord distances and first variation for the same five angular anchors. -/

namespace DiskCovering.N5.Lower.Energy.EnergyConvexity
open DiskCovering.N5.Lower.Candidate (candidateAnchors candidateAnchors_polar candidateAngles)
open Root (halfChord halfChord_in_branch_box radius radius_in_branch_box)
open Geometry.Basic (sqDist_eq vadd vsub)

open DiskCovering.N5.Lower.Energy.Network Geometry.Wheel.RelativeBoundaryAngle Geometry.Wheel.PolarChordDistance
open scoped BigOperators

noncomputable section

private theorem cos_wrap (x y : ℝ) :
    Real.cos (2 * Real.pi + x - y) = Real.cos (y - x) := by
  rw [show 2 * Real.pi + x - y = 2 * Real.pi - (y - x) by ring, Real.cos_two_pi_sub]

private theorem cos_separation (θ : Fin 5 → ℝ) (k : Fin 10) :
    Real.cos (separation θ k) =
      Real.cos (θ (vertices k).2 - θ (vertices k).1) := by
  fin_cases k <;> simp [separation, vertices, cos_wrap]

/-- Squared physical chord length for the prescribed pair and angular lift. -/
theorem chord_sq (θ : Fin 5 → ℝ) (k : Fin 10) :
    sqDist (unitPoint (θ (vertices k).1)) (unitPoint (θ (vertices k).2)) =
      2 - 2 * Real.cos (separation θ k) := by
  rw [sqDist_eq, unitPoint_sqNorm, unitPoint_sqNorm, cos_separation]
  unfold unitPoint
  rw [dot_polarPoint]
  ring

/-- The angular energy is the reduced network energy on the same chord endpoints. -/
theorem reducedEnergy_eq_energy (S : Stress) (θ : Fin 5 → ℝ) :
    reducedEnergy S (fun i => unitPoint (θ i)) = energy (pairWeights S) θ := by
  unfold reducedEnergy energy
  exact Finset.sum_congr rfl (fun k _ => by rw [chord_sq])

/-- The tangent velocity of a unit point under an angular increment from `a` to `b`. -/
def angularStep (a b : Fin 5 → ℝ) (i : Fin 5) : Point :=
  let p := unitPoint (a i)
  (-(p.2) * (b i - a i), p.1 * (b i - a i))

private theorem sin_difference_wrap (x y x' y' : ℝ) :
    Real.sin (2 * Real.pi + x - y) * ((2 * Real.pi + x' - y') - (2 * Real.pi + x - y)) =
      Real.sin (y - x) * ((y' - x') - (y - x)) := by
  have h : 2 * Real.pi + x - y = 2 * Real.pi - (y - x) := by ring
  conv_lhs => rw [h, Real.sin_two_pi_sub]
  ring

private theorem sin_difference_separation (a b : Fin 5 → ℝ) (k : Fin 10) :
    Real.sin (separation a k) * (separation b k - separation a k) =
      Real.sin (a (vertices k).2 - a (vertices k).1) *
        ((b (vertices k).2 - a (vertices k).2) - (b (vertices k).1 - a (vertices k).1)) := by
  fin_cases k <;> simp [separation, vertices, sin_difference_wrap] <;> (ring_nf; exact Or.inl True.intro)

private theorem chord_first_variation (a b : Fin 5 → ℝ) (i j : Fin 5) :
    sqDist (vadd (unitPoint (a i)) (angularStep a b i))
        (vadd (unitPoint (a j)) (angularStep a b j)) -
      sqDist (vsub (unitPoint (a i)) (angularStep a b i))
        (vsub (unitPoint (a j)) (angularStep a b j)) =
      4 * Real.sin (a j - a i) * ((b j - a j) - (b i - a i)) := by
  simp [sqDist, vadd, vsub, angularStep, unitPoint, polarPoint, Real.sin_sub]
  ring

/-- The centered difference of this quadratic network energy equals twice
its angular first variation. This is an exact polynomial identity. -/
theorem reducedEnergy_directional_difference (S : Stress) (a b : Fin 5 → ℝ) :
    reducedEnergy S (fun i => vadd (unitPoint (a i)) (angularStep a b i)) -
      reducedEnergy S (fun i => vsub (unitPoint (a i)) (angularStep a b i)) =
      2 * tangent (pairWeights S) a b := by
  unfold reducedEnergy tangent
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_sub, chord_first_variation]
  have h := sin_difference_separation a b k
  linear_combination -4 * pairWeights S k * h

/-- The weighted candidate rods have zero first variation for angular
motion of the five boundary anchors. This follows from their tangential balances. -/
theorem candidate_rod_energy_directional_difference (θ : Fin 5 → ℝ) :
    let S : Stress := ⟨stressW, stressT, stressV, stressS, stressE⟩
    let rightCenter := Root.Construction.right radius halfChord
    let leftCenter := Root.Construction.left radius halfChord
    let mirrorCenter := Root.Construction.reflect rightCenter
    let innerPoint := Root.Construction.inner halfChord
    rodEnergy S (fun i => vadd (candidateAnchors i) (angularStep candidateAngles θ i))
        rightCenter leftCenter mirrorCenter innerPoint -
      rodEnergy S (fun i => vsub (candidateAnchors i) (angularStep candidateAngles θ i))
        rightCenter leftCenter mirrorCenter innerPoint = 0 := by
  let r := radius
  let u := halfChord
  let δ := fun i => θ i - candidateAngles i
  have hstep (i : Fin 5) : angularStep candidateAngles θ i =
      (-(candidateAnchors i).2 * δ i, (candidateAnchors i).1 * δ i) := by
    unfold angularStep
    rw [show unitPoint (candidateAngles i) = candidateAnchors i from candidateAnchors_polar i]
  have hu0 : 0 ≤ u := by linarith only [halfChord_in_branch_box.1]
  have hur : u ≤ r := by linarith only [halfChord_in_branch_box.2, radius_in_branch_box.1]
  have hu1 : u < 1 := by linarith only [halfChord_in_branch_box.2]
  have hunit := Root.Construction.join2_unit hu0 hur hu1
  change (Root.Construction.x2 r u) ^ 2 + (Root.Construction.y2 r u) ^ 2 = 1 at hunit
  have hcross : Root.Construction.x2 r u * Root.Construction.y3 r u -
      Root.Construction.y2 r u * Root.Construction.x3 r u = Root.Construction.ss r := by
    unfold Root.Construction.x3 Root.Construction.y3
    linear_combination Root.Construction.ss r * hunit
  obtain ⟨_, _, _, _, hright, hleft, hear⟩ := stress_balance
  change Root.Construction.a u * Root.Construction.y2 r u -
      Root.Construction.b r u * Root.Construction.x2 r u = Root.Construction.b r u at hright
  change stressV * Root.Construction.q r u * Root.Construction.y3 r u =
      stressW * Root.Construction.b r u at hleft
  change stressE * Root.Construction.ss r = stressW * Root.Construction.b r u at hear
  let rightSlope := Root.Construction.a u * Root.Construction.y2 r u -
    Root.Construction.b r u * Root.Construction.x2 r u
  let leftSlope := Root.Construction.q r u * Root.Construction.y3 r u
  let earSlope := Root.Construction.x2 r u * Root.Construction.y3 r u -
    Root.Construction.y2 r u * Root.Construction.x3 r u
  calc
    _ = 4 * (stressW * rightSlope * (δ 1 - δ 4) +
        stressV * leftSlope * (δ 3 - δ 2) +
        stressE * earSlope * (δ 2 - δ 1 + δ 4 - δ 3)) := by
      simp only [rodEnergy, hstep, candidateAnchors, Root.Construction.join2, Root.Construction.join3,
        Root.Construction.right, Root.Construction.left, Root.Construction.reflect, sqDist, vadd, vsub]
      simp [rightSlope, leftSlope, earSlope, r, u]
      ring
    _ = 0 := by
      dsimp only [rightSlope, leftSlope, earSlope]
      rw [hright, ← mul_assoc stressV, hleft, hcross, hear]
      ring

end
end DiskCovering.N5.Lower.Energy.EnergyConvexity

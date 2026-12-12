module

public import DiskCovering.N5.Lower.Energy.Bridge
public import DiskCovering.N5.Lower.Energy.NetworkBounds
import Mathlib.Tactic

@[expose] public section

/-! The actual Neville–Bezdek coordinates are the weighted computational
minimizers for the network at the actual boundary anchors. -/

namespace DiskCovering.N5.Lower.Candidate
open DiskCovering.N5.Lower.Energy (candidateStress candidateStress_positive stressS stressT stressV stressW stress_balance)
open Root (halfChord radius)
open Geometry.Basic (vadd vsub)

open DiskCovering.N5.Lower.Energy.Network Root.Construction

noncomputable section

local notation "r" => radius
local notation "u" => halfChord
local notation "z" => Root.Construction.inner u
local notation "c₀" => right r u
local notation "c₂" => left r u
local notation "c₄" => reflect (right r u)

theorem candidate_mean₀ : c₀ = mean₀ candidateStress candidateAnchors z := by
  obtain ⟨hx, hy, _, _, _, _, _⟩ := stress_balance
  have hD := sideSum_pos candidateStress_positive
  change 0 < 1+stressW+stressT at hD
  apply Prod.ext
  · simp [right, mean₀, mean, candidateAnchors, candidateStress, Root.Construction.inner, join2, Fin.sum_univ_three]
    apply (eq_div_iff hD.ne').2
    unfold a at hx ⊢
    linear_combination hx
  · simp [right, mean₀, mean, candidateAnchors, candidateStress, Root.Construction.inner, join2, Fin.sum_univ_three]
    exact (eq_div_iff hD.ne').2 (by linear_combination hy)

theorem candidate_mean₂ : c₂ = mean₂ candidateStress candidateAnchors z := by
  obtain ⟨_, _, hx, _, _, _, _⟩ := stress_balance
  have hG := middleSum_pos candidateStress_positive
  have hG' : 0 < stressV+stressV+stressS := by
    change 0 < 2*stressV+stressS at hG
    linarith only [hG]
  apply Prod.ext
  · simp [left, mean₂, mean, candidateAnchors, candidateStress, Root.Construction.inner, join3, reflect,
      Fin.sum_univ_three]
    apply (eq_div_iff hG'.ne').2
    unfold q at hx ⊢
    linear_combination hx
  · simp [left, mean₂, mean, candidateAnchors, candidateStress, Root.Construction.inner, join3, reflect,
      Fin.sum_univ_three]

theorem candidate_mean₄ : c₄ = mean₄ candidateStress candidateAnchors z := by
  obtain ⟨hx, hy, _, _, _, _, _⟩ := stress_balance
  have hD := sideSum_pos candidateStress_positive
  change 0 < 1+stressW+stressT at hD
  apply Prod.ext
  · simp [right, reflect, mean₄, mean, candidateAnchors, candidateStress, Root.Construction.inner, join2,
      Fin.sum_univ_three]
    apply (eq_div_iff hD.ne').2
    unfold a at hx ⊢
    linear_combination hx
  · simp [right, reflect, mean₄, mean, candidateAnchors, candidateStress, Root.Construction.inner, join2,
      Fin.sum_univ_three]
    exact (eq_div_iff hD.ne').2 (by linear_combination -hy)

theorem candidate_hubMean : z = hubMean candidateStress candidateAnchors := by
  obtain ⟨hx, _, hleft, hhub, _, _, _⟩ := stress_balance
  let m := 1-2*u
  let D := sideSum candidateStress
  let G := middleSum candidateStress
  let A := 2*stressT/D
  let B := stressW*stressT/D
  let C := stressV*stressS/G
  have hd : D ≠ 0 := (sideSum_pos candidateStress_positive).ne'
  have hg : G ≠ 0 := (middleSum_pos candidateStress_positive).ne'
  have hh : A+B+C+C+B ≠ 0 := by
    have H := (hubSum_pos candidateStress_positive).ne'
    simpa [hubSum, candidateStress, mu, Fin.sum_univ_five, A, B, C, D, G] using H
  have hside : (1-m)+stressW*(x2 r u-m) = D*u := by
    dsimp [m, D, sideSum, candidateStress]
    unfold a at hx
    linear_combination -hx
  have hmid : 2*stressV*(x3 r u-m) = -G*r := by
    dsimp [m, G, middleSum, candidateStress]
    unfold q at hleft
    linear_combination -hleft
  have hbalance : A*(1-m)+2*B*(x2 r u-m)+2*C*(x3 r u-m) = 0 := calc
    _ = (2*stressT/D)*((1-m)+stressW*(x2 r u-m)) +
        (stressS/G)*(2*stressV*(x3 r u-m)) := by unfold A B C; ring
    _ = 2*stressT*u-stressS*r := by
      rw [hside, hmid]
      field_simp [hd, hg]
      ring
    _ = 0 := sub_eq_zero.mpr hhub
  apply Prod.ext
  · simp only [Root.Construction.inner, hubMean, mean, Fin.sum_univ_five]
    change m = (A*1+B*x2 r u+C*x3 r u+C*x3 r u+B*x2 r u)/(A+B+C+C+B)
    exact (eq_div_iff hh).2 (by linear_combination -hbalance)
  · simp only [Root.Construction.inner, hubMean, mean, Fin.sum_univ_five]
    change (0 : ℝ) = (A*0+B*y2 r u+C*y3 r u+C*(-y3 r u)+B*(-y2 r u))/(A+B+C+C+B)
    exact (eq_div_iff hh).2 (by ring)

/-- All four residual squares in the eliminated network vanish at the candidate. -/
theorem candidate_energy_eq :
    reducedEnergy candidateStress candidateAnchors =
      rodEnergy candidateStress candidateAnchors c₀ c₂ c₄ z := by
  rw [energy_completion candidateStress candidateStress_positive,
    ← candidate_mean₀, ← candidate_mean₂, ← candidate_mean₄, ← candidate_hubMean]
  simp [sqDist]

/-- The first variation vanishes in every angular direction. -/
theorem candidate_stationary (θ : Fin 5 → ℝ) :
    DiskCovering.N5.Lower.Energy.EnergyConvexity.tangent (pairWeights candidateStress) candidateAngles θ = 0 := by
  let v := DiskCovering.N5.Lower.Energy.EnergyConvexity.angularStep candidateAngles θ
  have hder := DiskCovering.N5.Lower.Energy.EnergyConvexity.reducedEnergy_directional_difference
    candidateStress candidateAngles θ
  simp_rw [show ∀ i, Geometry.Wheel.RelativeBoundaryAngle.unitPoint (candidateAngles i) = candidateAnchors i
    from candidateAnchors_polar] at hder
  have hcenter := centered_differences candidateStress candidateStress_positive
    candidateAnchors v c₀ c₂ c₄ z candidate_mean₀ candidate_mean₂
    candidate_mean₄ candidate_hubMean
  have hrod := DiskCovering.N5.Lower.Energy.EnergyConvexity.candidate_rod_energy_directional_difference θ
  dsimp only at hrod
  change rodEnergy candidateStress (fun i => vadd (candidateAnchors i) (v i)) c₀ c₂ c₄ z -
    rodEnergy candidateStress (fun i => vsub (candidateAnchors i) (v i)) c₀ c₂ c₄ z = 0 at hrod
  rw [hrod] at hcenter
  change reducedEnergy candidateStress (fun i => vadd (candidateAnchors i) (v i)) -
    reducedEnergy candidateStress (fun i => vsub (candidateAnchors i) (v i)) = _ at hder
  linarith only [hcenter, hder]

end
end DiskCovering.N5.Lower.Candidate

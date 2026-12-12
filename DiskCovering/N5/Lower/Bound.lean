module

public import DiskCovering.N5.Configuration
public import DiskCovering.Proof.StrictCompetitor
import DiskCovering.N5.Lower.Candidate.Rods
import DiskCovering.N5.Lower.Candidate.Balance
import DiskCovering.N5.Lower.Energy.Bridge
import DiskCovering.N5.Lower.Energy.NetworkBounds
import DiskCovering.N5.Lower.Geometry.RodTransport
import Mathlib.Tactic

/-! Compare an arbitrary strict cover with the exact Neville–Bezdek
configuration. The admissible angular comparison uses the full pentagon
domain. The two ear-deficit terms are paid for by the unused chord budgets. -/

namespace DiskCovering.N5.Lower
open Candidate (candidateAnchors candidateAnchors_polar candidateAngles candidate_admissible candidate_ear_first candidate_ear_second candidate_energy_eq candidate_rod_budget candidate_stationary cos_maxGap maxGap radius_lt_boundary_threshold rodBudget)
open Energy (candidateStress candidateStress_positive candidateWeights_bounds stressE stress_weight_bounds)
open DiskCovering.N5.Lower.Geometry (RodConfiguration strict_cover_rods)
open Root (radius radius_in_branch_box)
open DiskCovering.Proof (NoStrictCover)

open Root.Construction Energy.Network Energy.EnergyConvexity DiskCovering.Geometry.Wheel.RelativeBoundaryAngle

noncomputable section

private theorem competitor_energy_lt {σ : ℝ} (hσ : 0 ≤ σ) (hσr : σ < radius)
    (T : RodConfiguration σ radius) :
    energy (pairWeights candidateStress) T.angle +
      (7 / 10) * earDeficits maxGap T.angle < rodBudget candidateStress radius := by
  let S := candidateStress
  let p := fun i => unitPoint (T.angle i)
  have hr0 : 0 ≤ radius := hσ.trans hσr.le
  have hsqr : σ^2 < radius^2 := (sq_lt_sq₀ hσ hr0).mpr hσr
  have hpos : positive S := candidateStress_positive
  have hw := hpos.1
  have ht := hpos.2.1
  have hv := hpos.2.2.1
  have hs := hpos.2.2.2.1
  have hbound : 0.38 ≤ S.ear := by
    change 0.38 ≤ stressE
    linarith only [stress_weight_bounds.2.2.2.2.1]
  have hsem : Admissible maxGap T.angle := T.admissible
  have hβ := (radius_angle_bounds (β := maxGap) hr0 (by linarith only [radius_in_branch_box.2]) rfl).2.1
  have hdim : 2 - 2 * Real.cos maxGap = 4 * radius^2 := by
    rw [cos_maxGap]
    unfold cc
    ring
  have hgap1 : separation T.angle 4 = gap T.angle 1 := rfl
  have hgap2 : separation T.angle 9 = gap T.angle 3 := rfl
  have hear1 := ear_deficit_le_chord_slack hβ (gap_lower hsem 1) (hsem 1).2 hbound
  have hear2 := ear_deficit_le_chord_slack hβ (gap_lower hsem 3) (hsem 3).2 hbound
  rw [← hgap1, hdim, ← chord_sq T.angle 4] at hear1
  rw [← hgap2, hdim, ← chord_sq T.angle 9] at hear2
  change (7/10)*(maxGap - separation T.angle 4)^2 ≤ S.ear*(4*radius^2-sqDist (p 1) (p 2)) at hear1
  change (7/10)*(maxGap - separation T.angle 9)^2 ≤ S.ear*(4*radius^2-sqDist (p 3) (p 4)) at hear2
  have h0 : sqDist (p 0) T.c₀ < radius^2 := T.right_first.trans_lt hsqr
  have h1 := mul_le_mul_of_nonneg_left (T.right_second.trans hsqr.le) hw.le
  have h2 := mul_le_mul_of_nonneg_left (T.right_hub.trans hsqr.le) ht.le
  have h3 := mul_le_mul_of_nonneg_left (T.left_first.trans hsqr.le) hv.le
  have h4 := mul_le_mul_of_nonneg_left (T.left_second.trans hsqr.le) hv.le
  have h5 := mul_le_mul_of_nonneg_left (T.left_hub.trans hsqr.le) hs.le
  have h6 := mul_le_mul_of_nonneg_left (T.bottom_first.trans hsqr.le) hw.le
  have h7 := T.bottom_second.trans hsqr.le
  have h8 := mul_le_mul_of_nonneg_left (T.bottom_hub.trans hsqr.le) ht.le
  change energy (pairWeights S) T.angle + _ < rodBudget S radius
  rw [← reducedEnergy_eq_energy]
  have hcomp := reducedEnergy_le S hpos p T.c₀ T.c₂ T.c₄ T.hub
  change reducedEnergy S p + _ < rodBudget S radius
  refine lt_of_le_of_lt (add_le_add hcomp le_rfl) ?_
  unfold rodEnergy rodBudget earDeficits
  dsimp only [p] at hear1 hear2 h0 ⊢
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, hear1, hear2]

private theorem exclude_strict_coverage
    (hopt : energy (pairWeights candidateStress) candidateAngles = rodBudget candidateStress radius)
    (hstat : ∀ θ, tangent (pairWeights candidateStress) candidateAngles θ = 0)
    {r : ℝ} (hsmall : r < radius) (hr : feasible 5 r) : False := by
  obtain ⟨c, hc⟩ := hr
  obtain ⟨σ, hσ, hσr, ⟨T⟩⟩ := strict_cover_rods hc hsmall radius_lt_boundary_threshold
  have hr0 : 0 ≤ radius := hσ.trans hσr.le
  obtain ⟨hβ, _, h2β, hc1, hc2⟩ := radius_angle_bounds hr0
    (by linarith only [radius_in_branch_box.2]) (show maxGap = 2 * Real.arcsin radius from rfl)
  have hlower := energy_lower candidateWeights_bounds hβ h2β hc1 hc2 candidate_admissible
    T.admissible (hstat T.angle) candidate_ear_first candidate_ear_second
  rw [hopt] at hlower
  exact (not_lt_of_ge hlower) (competitor_energy_lt hσ hσr T)

/-- Every covering by five disks has radius at least the atlas root. -/
public theorem no_strict_cover : NoStrictCover 5 radius := by
  intro c r hc hr
  have ha : (fun i => unitPoint (candidateAngles i)) = candidateAnchors :=
    funext candidateAnchors_polar
  have hopt : energy (pairWeights candidateStress) candidateAngles =
      rodBudget candidateStress radius := by
    rw [← reducedEnergy_eq_energy, ha, candidate_energy_eq]
    exact candidate_rod_budget candidateStress
  exact exclude_strict_coverage hopt candidate_stationary hr ⟨c, hc⟩

end
end DiskCovering.N5.Lower

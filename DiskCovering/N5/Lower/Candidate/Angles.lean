module

public import DiskCovering.N5.Root.Contacts
public import DiskCovering.N5.Lower.Energy.Convexity
public import DiskCovering.Geometry.Wheel.PolarChordDistance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

@[expose] public section

/-! Counterclockwise angular lift of the atlas joins, starting at `(1, 0)`.
The two shoulder arcs are at the maximal single-disk width. -/

namespace DiskCovering.N5.Lower.Candidate
open Root (halfChord halfChord_in_branch_box radius radius_in_branch_box)

open Root.Construction

noncomputable section

def maxGap : ℝ := 2 * Real.arcsin radius
def firstJoinAngle : ℝ := Real.arccos (x2 radius halfChord)

def candidateAngles : Fin 5 → ℝ :=
  ![0, firstJoinAngle, firstJoinAngle + maxGap,
    2*Real.pi - (firstJoinAngle + maxGap), 2*Real.pi - firstJoinAngle]

def candidateAnchors : Fin 5 → Point :=
  ![(1,0), join2 radius halfChord, join3 radius halfChord,
    reflect (join3 radius halfChord), reflect (join2 radius halfChord)]

theorem radius_lt_boundary_threshold : radius < Real.sin (Real.pi / 4) := by
  rw [Real.sin_pi_div_four]
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hq : (1.4 : ℝ) < Real.sqrt 2 := by
    apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    linarith only [h]
  linarith only [hq, radius_in_branch_box.2]

private theorem radius_mem : radius ∈ Set.Icc (-1 : ℝ) 1 := by
  constructor <;> linarith only [radius_in_branch_box.1, radius_in_branch_box.2]

theorem maxGap_bounds : 0 ≤ maxGap ∧ maxGap < Real.pi / 2 := by
  have h0 : 0 ≤ Real.arcsin radius := Real.arcsin_nonneg.mpr (by
    linarith only [radius_in_branch_box.1])
  have h1 := Real.arcsin_lt_arcsin radius_mem.1 radius_lt_boundary_threshold (Real.sin_le_one _)
  rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at h1
  unfold maxGap
  constructor <;> linarith

theorem cos_maxGap : Real.cos maxGap = cc radius := by
  rw [maxGap, Real.cos_two_mul, Real.cos_arcsin]
  have h := Real.sq_sqrt (show 0 ≤ 1-radius^2 by
    have h0 : 0 ≤ radius := by linarith only [radius_in_branch_box.1]
    nlinarith only [(sq_le_sq₀ h0 (by norm_num : (0 : ℝ) ≤ 1)).mpr radius_mem.2])
  unfold cc
  linarith only [h]

theorem sin_maxGap : Real.sin maxGap = ss radius := by
  rw [maxGap, Real.sin_two_mul, Real.cos_arcsin, Real.sin_arcsin radius_mem.1 radius_mem.2]
  rfl

private theorem firstJoin_trig :
    Real.cos firstJoinAngle = x2 radius halfChord ∧
      Real.sin firstJoinAngle = y2 radius halfChord := by
  obtain ⟨_, _, _, hx, hy, _, _⟩ := coordinates_bounds
    radius_in_branch_box halfChord_in_branch_box
  have hu0 : 0 ≤ halfChord := by linarith only [halfChord_in_branch_box.1]
  have hur : halfChord ≤ radius := by
    linarith only [halfChord_in_branch_box.2, radius_in_branch_box.1]
  have hu1 : halfChord < 1 := by linarith only [halfChord_in_branch_box.2]
  have hu := join2_unit hu0 hur hu1
  change x2 radius halfChord^2 + y2 radius halfChord^2 = 1 at hu
  constructor
  · exact Real.cos_arccos (by linarith only [hx.1]) (by linarith only [hx.2])
  · unfold firstJoinAngle
    rw [Real.sin_arccos, show 1-x2 radius halfChord^2 = y2 radius halfChord^2 by linarith]
    exact Real.sqrt_sq (by linarith only [hy.1])

private theorem secondJoin_trig :
    Real.cos (firstJoinAngle + maxGap) = x3 radius halfChord ∧
      Real.sin (firstJoinAngle + maxGap) = y3 radius halfChord := by
  obtain ⟨hc, hs⟩ := firstJoin_trig
  constructor
  · rw [Real.cos_add, hc, hs, cos_maxGap, sin_maxGap]
    unfold x3
    ring
  · rw [Real.sin_add, hc, hs, cos_maxGap, sin_maxGap]
    unfold y3
    ring

/-- The exact polar coordinates of the five boundary joins. -/
theorem candidateAnchors_polar (i : Fin 5) :
    Geometry.Wheel.PolarChordDistance.polarPoint 1 (candidateAngles i) = candidateAnchors i := by
  obtain ⟨hc₂, hs₂⟩ := firstJoin_trig
  obtain ⟨hc₃, hs₃⟩ := secondJoin_trig
  fin_cases i <;>
    simp [candidateAngles, candidateAnchors, Geometry.Wheel.PolarChordDistance.polarPoint, join2, join3,
      reflect, hc₂, hs₂, hc₃, hs₃, Real.cos_two_pi_sub, Real.sin_two_pi_sub]

theorem candidate_gap_bounds :
    0 ≤ firstJoinAngle ∧ firstJoinAngle ≤ maxGap ∧
      0 ≤ 2*Real.pi-2*(firstJoinAngle+maxGap) ∧
      2*Real.pi-2*(firstJoinAngle+maxGap) ≤ maxGap := by
  obtain ⟨_, _, _, hx₂, _, hx₃, _⟩ := coordinates_bounds
    radius_in_branch_box halfChord_in_branch_box
  have hA0 : 0 ≤ firstJoinAngle := Real.arccos_nonneg _
  have hA : firstJoinAngle ≤ Real.pi/2 := by
    have h := Real.arccos_le_arccos (show 0 ≤ x2 radius halfChord by linarith only [hx₂.1])
    rwa [Real.arccos_zero] at h
  have hAB : firstJoinAngle+maxGap ≤ Real.pi := by linarith only [hA, maxGap_bounds.2]
  have hr0 : 0 ≤ radius := by linarith only [radius_in_branch_box.1]
  have hrs := (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 0.6093) hr0).mpr radius_in_branch_box.1
  refine ⟨hA0, ?_, by linarith only [hAB], ?_⟩
  · by_contra! h
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi maxGap_bounds.1
      (by linarith [Real.pi_pos]) h
    rw [cos_maxGap, firstJoin_trig.1] at hc
    unfold cc at hc
    linarith only [hx₂.1, hrs, hc]
  · have hc := Real.sq_sqrt (show 0 ≤ 1-radius^2 by
      nlinarith only [(sq_le_sq₀ hr0 (by norm_num : (0 : ℝ) ≤ 1)).mpr radius_mem.2])
    have hs : Real.sqrt (1-radius^2) < 0.8 := by
      apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
      linarith only [hc, hrs]
    have hm : Real.pi - Real.arcsin radius ≤ firstJoinAngle + maxGap := by
      by_contra! h
      have hs₀ := Real.arcsin_nonneg.mpr hr0
      have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi
        (show 0 ≤ firstJoinAngle + maxGap by linarith only [hA0, maxGap_bounds.1])
        (show Real.pi-Real.arcsin radius ≤ Real.pi by linarith only [hs₀]) h
      rw [Real.cos_pi_sub, Real.cos_arcsin, secondJoin_trig.1] at hcos
      linarith only [hs, hx₃.2, hcos]
    unfold maxGap at hm ⊢
    linarith only [hm]


theorem candidate_admissible : DiskCovering.N5.Lower.Energy.EnergyConvexity.Admissible maxGap candidateAngles := by
  obtain ⟨hA₀, hA₁, hm₀, hm₁⟩ := candidate_gap_bounds
  have hβ := maxGap_bounds.1
  intro i
  fin_cases i <;> simp [DiskCovering.N5.Lower.Energy.EnergyConvexity.gap, candidateAngles, Set.mem_Icc] <;>
    (first | exact hβ | constructor <;> linarith only [hA₀, hA₁, hm₀, hm₁])

theorem candidate_ear_first : DiskCovering.N5.Lower.Energy.EnergyConvexity.separation candidateAngles 4 = maxGap := by
  simp [candidateAngles, DiskCovering.N5.Lower.Energy.EnergyConvexity.separation]

theorem candidate_ear_second : DiskCovering.N5.Lower.Energy.EnergyConvexity.separation candidateAngles 9 = maxGap := by
  simp [candidateAngles, DiskCovering.N5.Lower.Energy.EnergyConvexity.separation]

end
end DiskCovering.N5.Lower.Candidate

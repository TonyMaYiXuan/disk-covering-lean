module

public import DiskCovering.N5.Lower.Energy.Network
public import DiskCovering.N5.Lower.Candidate.Angles
import DiskCovering.Geometry.Circle.CirclePairInnerPoint
import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.N5.Lower.Candidate
open Root (boundary_contact halfChord halfChord_in_branch_box radius radius_in_branch_box)

open Root.Construction

noncomputable section

/-- The sum of the nine disk-rod budgets and two diameter budgets. -/
def rodBudget (S : DiskCovering.N5.Lower.Energy.Network.Stress) (r : ℝ) : ℝ :=
  (2 + 2*S.rightOuter + 2*S.rightInner + 2*S.leftOuter + S.leftInner + 8*S.ear) * r^2

private theorem reflect_sqDist (p c : Point) :
    sqDist (reflect p) (reflect c) = sqDist p c := by
  unfold reflect sqDist
  dsimp only []
  ring

private theorem sqDist_comm (p c : Point) : sqDist p c = sqDist c p := by
  unfold sqDist
  ring

/-- All nine center-to-contact distances and both diameter bounds are tight. -/
theorem candidate_rod_budget (S : DiskCovering.N5.Lower.Energy.Network.Stress) :
    DiskCovering.N5.Lower.Energy.Network.rodEnergy S candidateAnchors (right radius halfChord) (left radius halfChord)
      (reflect (right radius halfChord)) (inner halfChord) = rodBudget S radius := by
  let r := radius
  let u := halfChord
  have hu0 : 0 ≤ u := by linarith only [halfChord_in_branch_box.1]
  have hur : u ≤ r := by linarith only [halfChord_in_branch_box.2, radius_in_branch_box.1]
  have hu1 : u < 1 := by linarith only [halfChord_in_branch_box.2]
  have hr1 : r ≤ 1 := by linarith only [radius_in_branch_box.2]
  have hR1 := right_first hu0 hur
  have hR2 := right_join2 hu0 hur hu1
  have hRi := right_inner hu0 hur
  have hLi := left_inner r u
  have hL3 := left_join3 hu0 hur hu1 hr1 boundary_contact
  have hS2 := (shoulder_contacts hu0 hur hu1 hr1).1
  have hChord : sqDist (join2 r u) (join3 r u) = 4*r^2 := by
    have h := (Geometry.Circle.CirclePairInnerPoint.midpoint_distance (join2 r u) (join3 r u)).1
    change sqDist (shoulder r u) (join2 r u) = _ at h
    rw [sqDist_comm (shoulder r u)] at h
    linarith only [h, hS2]
  have hflip1 : reflect (1,0) = (1,0) := by simp [reflect]
  have hflipi : reflect (inner u) = inner u := by simp [reflect, Root.Construction.inner]
  have hflipL : reflect (left r u) = left r u := by simp [reflect, left]
  have hL3' : sqDist (reflect (join3 r u)) (left r u) = r^2 := by
    rw [← hflipL, reflect_sqDist]
    exact hL3
  have hR1' : sqDist (1,0) (reflect (right r u)) = r^2 := by
    rw [← hflip1, reflect_sqDist]
    exact hR1
  have hRi' : sqDist (inner u) (reflect (right r u)) = r^2 := by
    rw [← hflipi, reflect_sqDist]
    exact hRi
  have hChord' : sqDist (join3 r u) (join2 r u) = 4*r^2 := by
    exact (sqDist_comm _ _).trans hChord
  unfold DiskCovering.N5.Lower.Energy.Network.rodEnergy rodBudget
  dsimp only [r, u] at hR1 hR2 hRi hLi hL3 hL3' hR1' hRi' hChord hChord'
  simp [candidateAnchors, reflect_sqDist, hR1, hR2, hRi, hLi, hL3, hL3', hR1',
    hRi', hChord, hChord']
  ring

end
end DiskCovering.N5.Lower.Candidate

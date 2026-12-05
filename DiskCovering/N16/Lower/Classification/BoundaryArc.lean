module

public import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.N16.Lower.Classification.BoundaryOwnerBinding
public import DiskCovering.N16.Lower.Classification.BoundaryOwner

@[expose] public section

/-! Each interval of the concrete anchor record is an actual Voronoi owner
arc of the same rotated covering. -/

namespace DiskCovering.N16.Classification

open DiskCovering.N16.Root

noncomputable section

def CyclicBoundaryOwnerWalk.anchorCenterIndex
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin model.ownerEntrySequence.length) : Fin m :=
  model.boundaryCycleSiteIndex (model.nextEntryIndex i)

theorem CyclicBoundaryOwnerWalk.anchorOwner_eq_center
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin model.ownerEntrySequence.length) :
    model.anchorOwner i = normalizedCoverCenters model (model.anchorCenterIndex i) := by
  exact model.boundaryCycleSite_eq_normalized_site (model.nextEntryIndex i)

private theorem CyclicBoundaryOwnerWalk.rotated_entry_point
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin model.ownerEntrySequence.length) :
    rotatePoint (-(model.entryTurn ⟨0, by
      have h := model.ownerEntrySequence_length_ge_eleven; omega⟩))
      (boundaryPoint (model.entryTurn i)) =
        boundaryPoint (model.normalizedEntryTurn i) := by
  rw [rotatePoint_boundaryPoint]
  apply congrArg boundaryPoint
  simp [CyclicBoundaryOwnerWalk.normalizedEntryTurn, sub_eq_add_neg]

/-- Both endpoints of an anchor interval belong to its actual rotated
owner's restricted Voronoi cell. -/
theorem CyclicBoundaryOwnerWalk.anchor_owner_endpoints
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (i : Fin model.ownerEntrySequence.length) :
    let owner := model.anchorCenterIndex i
    let anchors := model.boundaryAnchors hnoBoundary
    VoronoiCell (normalizedCoverCenters model) owner
        (Classification.Model.circlePoint (anchors.angle ⟨i.val, by omega⟩)) ∧
      VoronoiCell (normalizedCoverCenters model) owner
        (Classification.Model.circlePoint (anchors.angle ⟨i.val + 1, by omega⟩)) := by
  let turn := -(model.entryTurn ⟨0, by
    have h := model.ownerEntrySequence_length_ge_eleven; omega⟩)
  have hfirst := model.owner_cycle_tie hnoBoundary i
  have hsecond := model.owner_cycle_tie hnoBoundary (model.nextEntryIndex i)
  have hleft := (rotatePoint_voronoi turn centers (model.anchorCenterIndex i)
    (boundaryPoint (model.entryTurn i))).mpr hfirst.2.2
  have hright := (rotatePoint_voronoi turn centers (model.anchorCenterIndex i)
    (boundaryPoint (model.entryTurn (model.nextEntryIndex i)))).mpr hsecond.2.1
  change VoronoiCell (normalizedCoverCenters model) (model.anchorCenterIndex i)
    (rotatePoint turn (boundaryPoint (model.entryTurn i))) at hleft
  change VoronoiCell (normalizedCoverCenters model) (model.anchorCenterIndex i)
    (rotatePoint turn (boundaryPoint (model.entryTurn (model.nextEntryIndex i)))) at hright
  rw [model.rotated_entry_point i] at hleft
  rw [model.rotated_entry_point (model.nextEntryIndex i)] at hright
  constructor
  · change VoronoiCell (normalizedCoverCenters model) (model.anchorCenterIndex i)
      (Classification.Model.circlePoint (2 * Real.pi * model.anchorTurn ⟨i.val, by omega⟩))
    simpa [anchorTurn, i.isLt, Classification.Model.circlePoint, boundaryPoint, DiskCovering.UnitDiskVoronoi.boundaryPoint] using hleft
  · change VoronoiCell (normalizedCoverCenters model) (model.anchorCenterIndex i)
      (Classification.Model.circlePoint (2 * Real.pi * model.anchorTurn ⟨i.val + 1, by omega⟩))
    rw [model.anchorPoint_right i]
    exact hright

/-- The whole boundary interval between consecutive anchors has the same
actual Voronoi owner, including both endpoints and the final wrap interval. -/
theorem CyclicBoundaryOwnerWalk.anchor_owner_arc
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (i : Fin model.ownerEntrySequence.length) (θ : ℝ)
    (hlo : (model.boundaryAnchors hnoBoundary).angle ⟨i.val, by omega⟩ ≤ θ)
    (hhi : θ ≤ (model.boundaryAnchors hnoBoundary).angle ⟨i.val + 1, by omega⟩) :
    VoronoiCell (normalizedCoverCenters model) (model.anchorCenterIndex i)
      (Classification.Model.circlePoint θ) := by
  let : NeZero m := ⟨Nat.ne_of_gt model.count_positive⟩
  let u0 := model.anchorTurn ⟨i.val, by omega⟩
  let u1 := model.anchorTurn ⟨i.val + 1, by omega⟩
  let u := θ / (2 * Real.pi)
  have hpi : 0 < 2 * Real.pi := by positivity
  change 2 * Real.pi * u0 ≤ θ at hlo
  change θ ≤ 2 * Real.pi * u1 at hhi
  have hu0 : u0 ≤ u := by
    apply (le_div_iff₀ hpi).mpr
    nlinarith [hlo]
  have hu1 : u ≤ u1 := by
    apply (div_le_iff₀ hpi).mpr
    nlinarith [hhi]
  have hspan : u1 - u0 ≤ 1/2 := by
    have hcap := model.anchorTurn_gap_le_cap hnoBoundary i
    have hconst : (Classification.Input.gapCapTurns : ℝ) ≤ 1/2 := by
      norm_num [Classification.Input.gapCapTurns]
    exact hcap.trans hconst
  have hend := model.anchor_owner_endpoints hnoBoundary i
  have hleft : VoronoiCell (normalizedCoverCenters model) (model.anchorCenterIndex i)
      (boundaryPoint u0) := by
    exact hend.1
  have hright : VoronoiCell (normalizedCoverCenters model) (model.anchorCenterIndex i)
      (boundaryPoint u1) := by
    exact hend.2
  have hrsmall : r^2 < 1 := by
    have hr := model.cover.1
    nlinarith [model.radius_below_candidate, radius_twice_lt_one]
  have hnormalized := model.normalized_cover_and_private
  have hcell := irredundant_cell_contains_cap hnormalized.1 hnormalized.2.1
    hnormalized.2.2.1 hrsmall (model.anchorCenterIndex i)
    (boundaryPoint u0) (boundaryPoint u1)
    (boundaryPoint_sqNorm u0) (boundaryPoint_sqNorm u1) hleft hright
    (boundaryPoint u) (boundaryPoint_short_arc_cap hu0 hu1 hspan)
  have hangle : 2 * Real.pi * u = θ := by
    dsimp [u]
    field_simp [ne_of_gt hpi]
  have hpoint : boundaryPoint u = Classification.Model.circlePoint θ := by
    simp [boundaryPoint, DiskCovering.UnitDiskVoronoi.boundaryPoint, Classification.Model.circlePoint, hangle]
  simpa [hpoint] using hcell

end
end DiskCovering.N16.Classification

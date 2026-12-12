module

public import DiskCovering.N17.Lower.Candidate.Exclusion
meta import DiskCovering.N17.Lower.Candidate.Exclusion
public import DiskCovering.Geometry.Radial.BoundaryPhase
meta import DiskCovering.Geometry.Radial.BoundaryPhase

@[expose] public section

namespace DiskCovering.N17.Lower.Candidate
open Geometry.Basic (length_nonneg length_sq sqNorm vsub)

open scoped BigOperators
open Classification.DirectCertificate Geometry.UnitDiskVoronoi

private theorem full_rods_in_list : ∀ e : Fin 84,
    sortedEdge (Root.OriginalData.fullEdges e).1.val (Root.OriginalData.fullEdges e).2.val ∈
      rods candidateFaces := by native_decide

/-- The same exclusion in the real cyclic gauge used by direct-role
classification.  Rotating the entire realization fixes q0 and all labels;
the real angle origin is otherwise arbitrary. -/
theorem lifted_candidate_exclusion {s : ℝ} (hs : 0≤s) (hsr : s<radius)
    (X : LiftedRealization candidateFaces s)
    (hnorm : ∀ i<49,sqNorm (X.node i)≤1) : False := by
  let a := Geometry.Radial.BoundaryPhase.gap 12 X.turn
  let q : Fin 49 → Point := fun i => rotatePoint (-X.turn 0) (X.node i.val)
  apply candidate_exclusion s hs hsr q a
  · intro i
    dsimp [a, Geometry.Radial.BoundaryPhase.gap]
    exact sub_nonneg.mpr (X.ordered i.val (i.val+1) (by omega) (by omega))
  · intro i
    simpa [a,Geometry.Radial.BoundaryPhase.gap,gapUpper,DiskCovering.N17.Lower.Classification.arcTurnCap] using X.arc_upper i.val i.isLt
  · exact Geometry.Radial.BoundaryPhase.sum_gap_of_period X.period
  · intro i
    change rotatePoint (-X.turn 0) (X.node i.val) = _
    rw [X.anchor i.val i.isLt]
    exact Geometry.Radial.BoundaryPhase.rotate_to_prefix 12 X.turn i.val i.isLt.le
  · intro e
    have hrod := X.rod _ (full_rods_in_list e)
    rw [sorted_rod_length] at hrod
    dsimp only [q]
    rw [Geometry.Radial.BoundaryPhase.sqDist_rotatePoint]
    have hsq := length_sq (vsub (X.node (Root.OriginalData.fullEdges e).1.val)
      (X.node (Root.OriginalData.fullEdges e).2.val))
    change _=sqDist _ _ at hsq
    have hn := length_nonneg (vsub (X.node (Root.OriginalData.fullEdges e).1.val)
      (X.node (Root.OriginalData.fullEdges e).2.val))
    nlinarith
  · intro i
    dsimp only [q]
    rw [sqNorm_rotatePoint]
    exact hnorm i.val i.isLt

end DiskCovering.N17.Lower.Candidate

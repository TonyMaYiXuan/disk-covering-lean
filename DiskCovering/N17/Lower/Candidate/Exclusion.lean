module

public import DiskCovering.N17.Lower.Candidate.NecessaryRows
meta import DiskCovering.N17.Lower.Candidate.NecessaryRows
public import DiskCovering.N17.Lower.Candidate.SameRoot
meta import DiskCovering.N17.Lower.Candidate.SameRoot

@[expose] public section

/-! Complete exclusion of every strictly smaller realization of the actual
candidate graph.  The real node coordinates and all twelve angular gaps
are arbitrary.  All 26 universal localization proofs and the original
82-dimensional isolation are instantiated below; no symmetry premise or
unproved root, phase-box, Gram, or matrix hypothesis remains.
-/

namespace DiskCovering.N17.Lower.Candidate
open Geometry.Basic (sqNorm)

open scoped BigOperators

private theorem local_anchor_binding : ∀ a : Fin 11,
    Root.OriginalData.localNodeToFull (IsolationForm.anchor a)=Root.OriginalData.anchorNode a.succ := by
  native_decide

private theorem local_zero_binding :
    Root.OriginalData.localNodeToFull 0=Root.OriginalData.anchorNode 0 := by native_decide

theorem PhysicalRealization.no_smaller (X : PhysicalRealization)
    (s : ℝ) (hs : 0≤s) (hsr : s<radius)
    (hrods : ∀ e, sqDist (X.node (Root.OriginalData.fullEdges e).1)
      (X.node (Root.OriginalData.fullEdges e).2)≤s^2) : False := by
  let q : Fin 42 → Point := fun v => X.node (Root.OriginalData.localNodeToFull v)
  have hq0 : q 0=(1,0) := by
    dsimp [q]
    rw [local_zero_binding,X.anchor,phase_zero]
    simp [Geometry.Circle.CirclePhaseBall.point]
  have hlocal := Reflection.local_rods_of_full X.node s hrods
  have hbox := Necessary.full_domain_final_box X
  apply exactRoot_no_smaller_in_final_box s hs hsr q hq0 hlocal
    (fun i : Fin 11 => phase X.gap i.succ) hbox
  intro a
  dsimp [q]
  rw [local_anchor_binding,X.anchor]

/-- Public physical endpoint for the complete candidate branch.  Only the
actual necessary graph, cyclic boundary gaps, anchor positions and node
norms occur in its premises.  In particular no localization bounds occur.
-/
theorem candidate_exclusion (s : ℝ) (hs : 0≤s) (hsr : s<radius)
    (q : Fin 49 → Point) (a : Fin 12 → ℝ)
    (ha0 : ∀ i,0≤a i) (haU : ∀ i,a i≤(gapUpper : ℝ)) (hasum : ∑ i,a i=1)
    (hanchor : ∀ i,q (Root.OriginalData.anchorNode i)=Geometry.Circle.CirclePhaseBall.point (phase a i))
    (hrods : ∀ e,sqDist (q (Root.OriginalData.fullEdges e).1)
      (q (Root.OriginalData.fullEdges e).2)≤s^2)
    (hnorm : ∀ v,sqNorm (q v)≤1) : False := by
  have hu := radius_lt_localization_upper
  have hupper : s^2≤(localizationRadiusUpper : ℝ)^2 := by
    have hp := Root.radius_positive
    nlinarith
  let X : PhysicalRealization :=
    { node := q
      gap := a
      gap_nonneg := ha0
      gap_upper := haU
      gap_sum := hasum
      anchor := hanchor
      rod := fun e => (hrods e).trans hupper
      norm := hnorm }
  exact X.no_smaller s hs hsr hrods

end DiskCovering.N17.Lower.Candidate

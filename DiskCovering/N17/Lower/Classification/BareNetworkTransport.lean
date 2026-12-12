module

public import DiskCovering.N17.Lower.Classification.WeakBareCertificate
meta import DiskCovering.N17.Lower.Classification.WeakBareCertificate
public import DiskCovering.N17.Lower.Classification.BareRoleInput
meta import DiskCovering.N17.Lower.Classification.BareRoleInput
public import DiskCovering.N17.Lower.Classification.RodSemantics
meta import DiskCovering.N17.Lower.Classification.RodSemantics
public import DiskCovering.Geometry.Rod.CyclicBoundaryFrame
meta import DiskCovering.Geometry.Rod.CyclicBoundaryFrame
public import DiskCovering.N17.Lower.Residual.RoleNecessary
meta import DiskCovering.N17.Lower.Residual.RoleNecessary

@[expose] public section

/-! Actual continuous transports for every B11/B13 shared-role branch.

All anchors, centers and original face witnesses are acted on by one
rotation or reflection.  Cyclic reversal changes the indexing and the
frame of an arbitrary realization; it is not a symmetry assertion about
that realization.  The original 25 role graphs are read from RoleInput.
-/

namespace DiskCovering.N17.Lower.Classification
open Geometry.Basic (length sqNorm vsub)

open Geometry.UnitDiskVoronoi Geometry.Rod.BoundaryPhase Geometry.Radial.BoundaryPhase
open scoped BigOperators

namespace BareTransport
open Geometry.Basic (length sqNorm vsub)

noncomputable section

/-- A checked map of original nodes and rods gives a physical realization
of the original source graph, with a single common isometry for all nodes. -/
theorem physical_transport (source target : Residual.Roles.Graph)
    (hb : source.b=target.b)
    (m : CyclicMap target.b) (nodeMap : Nat → Nat)
    (ha : ∀ i<source.b,nodeMap i=m.index i)
    (hn : ∀ i<source.n,nodeMap i<target.n)
    (he : ∀ e∈source.edges,
      DiskCovering.N17.Lower.Classification.DirectCertificate.sortedEdge (nodeMap e.1) (nodeMap e.2)∈target.edges)
    (ho : source.originNodes=[])
    (X : Residual.Roles.PhysicalRealization target) :
    Nonempty (Residual.Roles.PhysicalRealization source) := by
  let t := Residual.Roles.prefix X.gap
  let φ := m.turn t
  let a := Geometry.Radial.BoundaryPhase.gap source.b φ
  let q : Nat → Point := fun i => m.frame t (X.node (nodeMap i))
  have hprefix (i : Nat) (hi : i≤source.b) : Residual.Roles.prefix a i=φ i-φ 0 :=
    Geometry.Radial.BoundaryPhase.prefix_gap source.b φ i hi
  have hperiod : φ source.b=φ 0+1 := by rw [hb]; exact m.turn_period t
  have hzero : φ 0=0 := m.turn_zero t
  have hstep (i : Fin source.b) :
      a i=t (m.gapIndex ⟨i.val,by simpa only [← hb] using i.isLt⟩+1)-
        t (m.gapIndex ⟨i.val,by simpa only [← hb] using i.isLt⟩) :=
    m.turn_step t X.period ⟨i.val,by simpa only [← hb] using i.isLt⟩
  refine ⟨{
    node := q
    gap := a
    gap_nonneg := ?_
    gap_upper := ?_
    gap_sum := ?_
    anchor := ?_
    rod := ?_
    norm := ?_
    origin := ?_ }⟩
  · intro i
    rw [hstep i]
    exact sub_nonneg.mpr (Residual.Roles.prefix_monotone X.gap X.gap_nonneg (by omega))
  · intro i
    rw [hstep i]
    exact X.arc_upper _ (m.gapIndex_lt _)
  · exact Geometry.Radial.BoundaryPhase.sum_gap_of_period hperiod
  · intro i hi
    change m.frame t (X.node (nodeMap i))=boundaryPoint (Residual.Roles.prefix a i)
    rw [ha i hi,X.anchor _ (m.index_lt i),m.frame_point,hprefix i (by omega),hzero,sub_zero]
  · intro e he'
    change length (vsub (m.frame t (X.node (nodeMap e.1)))
      (m.frame t (X.node (nodeMap e.2))))≤_
    rw [m.frame_length]
    have hr := X.rod _ (he e he')
    rwa [DiskCovering.N17.Lower.Classification.DirectCertificate.sorted_rod_length] at hr
  · intro i hi
    change sqNorm (m.frame t (X.node (nodeMap i)))≤1
    rw [m.frame_norm]
    exact X.norm _ (hn i hi)
  · intro i hi
    simp [ho] at hi

end
end BareTransport

namespace BareRoles
open Geometry.Basic (length sqNorm vsub)

noncomputable section

/-- The same original target numbering used by every weak bare certificate,
with an arbitrary angular origin and the actual competitor radius. -/
structure LiftedRealization (p : Parameter) (ρ : ℝ) where
  node : Nat → Point
  turn : Nat → ℝ
  anchor : ∀ i<p.b,node i=boundaryPoint (turn i)
  rod : ∀ e∈(graph p).edges,length (vsub (node e.1) (node e.2))≤ρ
  period : turn p.b=turn 0+1
  ordered : ∀ i j,i≤j → j≤p.b → turn i≤turn j
  arc_upper : ∀ i<p.b,turn (i+1)-turn i≤arcTurnCap

theorem LiftedRealization.physical {p : Parameter} {ρ : ℝ}
    (X : LiftedRealization p ρ) (hρ : ρ≤structuralUpper)
    (hnorm : ∀ i<49,sqNorm (X.node i)≤1) :
    Nonempty (Residual.Roles.PhysicalRealization (graph p)) := by
  let a := Geometry.Radial.BoundaryPhase.gap p.b X.turn
  let q : Nat → Point := fun i => rotatePoint (-X.turn 0) (X.node i)
  refine ⟨{
    node := q
    gap := a
    gap_nonneg := ?_
    gap_upper := ?_
    gap_sum := ?_
    anchor := ?_
    rod := ?_
    norm := ?_
    origin := ?_ }⟩
  · intro i
    have hi : i.val < p.b := by simpa only [graph] using i.isLt
    exact sub_nonneg.mpr (X.ordered i.val (i.val+1) (by omega) (by omega))
  · intro i
    have hi : i.val < p.b := by simpa only [graph] using i.isLt
    change X.turn (i.val+1) - X.turn i.val ≤ (Residual.Roles.A : ℝ)
    have h := X.arc_upper i.val hi
    norm_num [Residual.Roles.A, arcTurnCap] at h ⊢
    exact h
  · exact Geometry.Radial.BoundaryPhase.sum_gap_of_period X.period
  · intro i hi
    change i < p.b at hi
    change rotatePoint (-X.turn 0) (X.node i) = _
    rw [X.anchor i hi]
    exact Geometry.Radial.BoundaryPhase.rotate_to_prefix p.b X.turn i hi.le
  · intro e he
    have hr := X.rod e he
    change length (vsub (rotatePoint (-X.turn 0) (X.node e.1))
      (rotatePoint (-X.turn 0) (X.node e.2))) ≤ _
    rw [length_vsub_rotatePoint]
    have hu : (structuralUpper : ℝ) = (Residual.Roles.U : ℝ) := by
      norm_num [Residual.Roles.U,structuralUpper]
    exact hr.trans (hρ.trans_eq hu)
  · intro i hi
    change sqNorm (rotatePoint (-X.turn 0) (X.node i))≤1
    rw [sqNorm_rotatePoint]
    exact hnorm i hi
  · simp [graph]

end

/-- This second gate reads the final original RoleInput graph directly,
including its original witness order and all its original rod endpoints. -/
def physicalCheck (r : Row) : Bool :=
  let g := (Residual.Roles.Actual.bundle r.role).graph
  decide (g.b=r.parameter.b ∧ (r.parameter.b=11 ∨ r.parameter.b=13) ∧
    anchorMap r 0<r.parameter.b ∧ g.originNodes=[] ∧
    (∀ i : Fin g.b,nodeMap r i.val=cyclic r.parameter.b (anchorMap r 0) r.reflected i.val) ∧
    (∀ i : Fin g.n,nodeMap r i.val<49) ∧
    (∀ e∈g.edges,DiskCovering.N17.Lower.Classification.DirectCertificate.sortedEdge (nodeMap r e.1) (nodeMap r e.2)∈
      (graph r.parameter).edges))

theorem actual_physical_checked : actualRows.all physicalCheck=true := by native_decide

noncomputable section

theorem checked_role_excludes (r : Row) (hc : physicalCheck r=true)
    (X : Residual.Roles.PhysicalRealization (graph r.parameter)) : False := by
  let g := (Residual.Roles.Actual.bundle r.role).graph
  have hh : g.b=r.parameter.b ∧ (r.parameter.b=11 ∨ r.parameter.b=13) ∧
      anchorMap r 0<r.parameter.b ∧ g.originNodes=[] ∧
      (∀ i : Fin g.b,nodeMap r i.val=cyclic r.parameter.b (anchorMap r 0) r.reflected i.val) ∧
      (∀ i : Fin g.n,nodeMap r i.val<49) ∧
      (∀ e∈g.edges,DiskCovering.N17.Lower.Classification.DirectCertificate.sortedEdge (nodeMap r e.1) (nodeMap r e.2)∈
        (graph r.parameter).edges) := of_decide_eq_true hc
  obtain ⟨hb,_hcount,hshift,horigin,hanchor,hnodes,hedges⟩ := hh
  let m : CyclicMap r.parameter.b := ⟨⟨anchorMap r 0,hshift⟩,r.reflected⟩
  obtain ⟨Y⟩ := DiskCovering.N17.Lower.Classification.BareTransport.physical_transport g (graph r.parameter) hb m (nodeMap r)
    (by
      intro i hi
      have h := hanchor ⟨i,hi⟩
      cases hr : r.reflected <;>
        simpa [m, Geometry.Rod.BoundaryPhase.CyclicMap.index, cyclic, graph, hr] using h)
    (by intro i hi; exact hnodes ⟨i,hi⟩) hedges horigin X
  exact Residual.Roles.Actual.exclusion r.role Y

/-- Every old small-domain role branch is now an actual geometric
contradiction.  The full weak-domain dispatcher calls this theorem after
its finite role branch has checked membership. -/
theorem physical_role_excludes (p : Parameter) (hp : p∈domain)
    (X : Residual.Roles.PhysicalRealization (graph p)) : False := by
  obtain ⟨r,hr,hparam,_⟩ := actual_dispatch p hp
  have hc := List.all_eq_true.mp actual_physical_checked r hr
  cases hparam
  exact checked_role_excludes r hc X

end
end BareRoles
end DiskCovering.N17.Lower.Classification

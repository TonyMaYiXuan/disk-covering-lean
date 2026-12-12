module

public import DiskCovering.N14.Lower.Classification.ModelTransport
public import DiskCovering.N14.Lower.Candidate.AngleSimplex

@[expose] public section

/-! A full model retains the original prepared cover, all its sites and all
its actual faces.  The point map is tied to one physical rigid frame.
Checked finite transports preserve these identities as well as every rod
and the complete lifted angle domain. -/

namespace DiskCovering.N14.Lower.Classification
open Geometry.Basic (Rotation length sqNorm unitDisk_iff vsub)

open scoped BigOperators
open Geometry.UnitDiskVoronoi Geometry.Rod.UnitDiskVoronoi Geometry.Radial.BoundaryPhase Geometry.Rod.BoundaryPhase DiskCovering.N14.Lower.Classification.ModelTransport

noncomputable section

theorem rotatePoint_surjective (t : ℝ) : Function.Surjective (rotatePoint t) := by
  let Q : Rotation := ⟨Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t),
    Real.cos_sq_add_sin_sq _⟩
  intro p
  exact ⟨Q.inverse.apply p, Q.apply_inverse p⟩

theorem cyclicFrame_surjective {b : ℕ} (F : CyclicMap b) (t : ℕ → ℝ) :
    Function.Surjective (F.frame t) := by
  cases hr : F.reversed
  · intro p
    obtain ⟨q, hq⟩ := rotatePoint_surjective (-t F.shift.val) p
    refine ⟨q, ?_⟩
    simpa only [Geometry.Rod.BoundaryPhase.CyclicMap.frame, hr, Bool.false_eq_true, ite_false] using hq
  · intro p
    refine ⟨Geometry.Basic.UnitReflection.apply (boundaryPoint (t F.shift.val)) p, ?_⟩
    simp only [Geometry.Rod.BoundaryPhase.CyclicMap.frame, hr, ite_true]
    exact Geometry.Basic.UnitReflection.involutive _ p (boundaryPoint_sqNorm _)

/-- The same real prepared cover supplies every center and face witness.
In particular the face equivalence certifies completeness of the table;
the geometric classification must construct this equivalence, not merely
find a subgraph with short edges. -/
structure FullModelRealization {ρ : ℝ} (D : ActualBoundaryData ρ)
    {b f : ℕ} (M : Model b f) where
  valid : M.Valid
  point : ℕ → Point
  turn : ℕ → ℝ
  site : Fin 14 ≃ Fin D.prepared.m
  face : Fin f ≃ D.prepared.toPreparedCover.Face
  anchor : Fin b ≃ Fin D.boundaryCount
  pose : Point → Point
  pose_surjective : Function.Surjective pose
  pose_norm : ∀ p, sqNorm (pose p) = sqNorm p
  pose_sqDist : ∀ p q, sqDist (pose p) (pose q) = sqDist p q
  site_node : ∀ i : Fin 14, point (b + i) = pose (D.prepared.center (site i))
  face_node : ∀ i : Fin f,
    point (b + 14 + i) = pose (D.prepared.toPreparedCover.faceWitness (face i))
  anchor_node : ∀ i : Fin b,
    point i = pose (boundaryPoint (D.cycle.turns (anchor i).castSucc))
  face_incidence : ∀ (i : Fin f) (v : Fin 14),
    v.val ∈ M.face i ↔ site v ∈ (face i).val
  outer_exact : ∀ i : Fin 14,
    i.val < b ↔ site i ∈ D.prepared.toPreparedCover.boundaryOwners
  anchor_phase : ∀ i : Fin b, point i = boundaryPoint (turn i)
  turn_zero : turn 0 = 0
  turn_period : turn b = turn 0 + 1
  gap_domain : ∀ i : Fin b,
    0 ≤ turn (i.val + 1) - turn i ∧
      turn (i.val + 1) - turn i ≤ responsibilityCap
  rods : ∀ e ∈ M.edges, length (vsub (point e.1) (point e.2)) ≤ ρ

namespace FullModelRealization
open Geometry.Basic (unitDisk_iff)

variable {ρ : ℝ} {D : ActualBoundaryData ρ} {b f : ℕ} {M : Model b f}

/-- The original whole-disk covering survives label transport and the
single physical frame. It is not inferred from the rod inequalities. -/
theorem covers (R : FullModelRealization D M) :
    DiskCovering.covers 14 (fun i => R.point (b + i)) ρ := by
  refine ⟨D.prepared.cover.1, ?_⟩
  intro p hp
  obtain ⟨q, hq⟩ := R.pose_surjective p
  have hqunit : inUnitDisk q := by
    rw [unitDisk_iff] at hp ⊢
    rw [← hq, R.pose_norm] at hp
    exact hp
  obtain ⟨i, hi⟩ := D.prepared.cover.2 q hqunit
  refine ⟨R.site.symm i, ?_⟩
  change sqDist p (R.point (b + (R.site.symm i).val)) ≤ ρ ^ 2
  rw [R.site_node, R.site.apply_symm_apply, ← hq, R.pose_sqDist]
  exact hi

theorem prefix_bounds (R : FullModelRealization D M) (i : Fin b) :
    (i.val : ℝ) * responsibilityCap - ((b : ℝ) * responsibilityCap - 1) ≤ R.turn i ∧
      R.turn i ≤ (i.val : ℝ) * responsibilityCap := by
  simpa only [R.turn_zero, sub_zero] using
    normalized_turn_bounds R.turn responsibilityCap R.turn_period
      (fun j hj => (R.gap_domain ⟨j, hj⟩).2) i.val i.isLt.le

/-- All sites, every original face witness, every anchor, and the full angle
domain move together under the checked finite isomorphism. -/
def transport {T : Model b f} (R : FullModelRealization D M) (P : Transport)
    (h : DiskCovering.N14.Lower.Classification.ModelTransport.check M T P = true) : FullModelRealization D T := by
  have hs := DiskCovering.N14.Lower.Classification.ModelTransport.sound M T P h
  unfold ModelTransport.Transport.Checks at hs
  rcases hs with ⟨_, hv, hsite, hanchor, hface, _, _, _, _, _, _, _, _, _, _, _,
    hnodeAnchor, hnodeSite, hnodeFace, _, hfaceMap, houter, _, _⟩
  let F := DiskCovering.N14.Lower.Classification.ModelTransport.frame h
  let pe := P.site.equiv 14 hsite
  let fe := P.face.equiv f hface
  let ae := P.anchor.equiv b hanchor
  have hdomain := DiskCovering.N14.Lower.Classification.ModelTransport.placement_angle_domain h R.turn R.turn_period R.gap_domain
  refine {
    valid := hv
    point := DiskCovering.N14.Lower.Classification.ModelTransport.placement h R.turn R.point
    turn := F.turn R.turn
    site := pe.symm.trans R.site
    face := fe.symm.trans R.face
    anchor := ae.symm.trans R.anchor
    pose := fun p => F.frame R.turn (R.pose p)
    pose_surjective := (cyclicFrame_surjective F R.turn).comp R.pose_surjective
    pose_norm := ?_
    pose_sqDist := ?_
    site_node := ?_
    face_node := ?_
    anchor_node := ?_
    face_incidence := ?_
    outer_exact := ?_
    anchor_phase := DiskCovering.N14.Lower.Classification.ModelTransport.placement_anchors h R.turn R.point R.anchor_phase
    turn_zero := hdomain.1
    turn_period := ?_
    gap_domain := hdomain.2.2.1
    rods := DiskCovering.N14.Lower.Classification.ModelTransport.placement_rods h R.turn R.point ρ R.rods }
  · intro p
    rw [F.frame_norm, R.pose_norm]
  · intro p q
    rw [F.frame_sqDist, R.pose_sqDist]
  · intro i
    unfold DiskCovering.N14.Lower.Classification.ModelTransport.placement
    rw [hnodeSite i]
    change F.frame R.turn (R.point (b + (pe.symm i).val)) = _
    rw [R.site_node]
    rfl
  · intro i
    unfold DiskCovering.N14.Lower.Classification.ModelTransport.placement
    rw [hnodeFace i]
    change F.frame R.turn (R.point (b + 14 + (fe.symm i).val)) = _
    rw [R.face_node]
    rfl
  · intro i
    unfold DiskCovering.N14.Lower.Classification.ModelTransport.placement
    rw [hnodeAnchor i]
    change F.frame R.turn (R.point (ae.symm i).val) = _
    rw [R.anchor_node]
    rfl
  · intro i v
    exact (hfaceMap i v).trans (R.face_incidence (fe.symm i) (pe.symm v))
  · intro i
    exact (houter i).symm.trans (R.outer_exact (pe.symm i))
  · change (frame h).turn R.turn b = (frame h).turn R.turn 0 + 1
    rw [hdomain.1, zero_add]
    exact hdomain.2.1

end FullModelRealization

/-- This is the geometric, finite-label identification still to be supplied
by the normal-form proof. Its maps range over the complete original sets. -/
structure ActualModelIdentification {ρ : ℝ} (D : ActualBoundaryData ρ)
    {b f : ℕ} (M : Model b f) where
  valid : M.Valid
  boundary_eq : D.boundaryCount = b
  site : Fin 14 ≃ Fin D.prepared.m
  face : Fin f ≃ D.prepared.toPreparedCover.Face
  owner : ∀ i : Fin b,
    site ⟨i.val, lt_of_lt_of_le i.isLt valid.2.1⟩ =
      D.cycle.owner (D.previous ⟨i.val, by simpa only [boundary_eq] using i.isLt⟩)
  incidence : ∀ (i : Fin f) (v : Fin 14),
    v.val ∈ M.face i ↔ site v ∈ (face i).val
  outer_exact : ∀ i : Fin 14,
    i.val < b ↔ site i ∈ D.prepared.toPreparedCover.boundaryOwners

namespace ActualModelIdentification
open Geometry.Basic (length vsub)

variable {ρ : ℝ} {D : ActualBoundaryData ρ} {b f : ℕ} {M : Model b f}
    (I : ActualModelIdentification D M)

def anchorEquiv : Fin b ≃ Fin D.boundaryCount where
  toFun i := ⟨i.val, by simpa only [I.boundary_eq] using i.isLt⟩
  invFun i := ⟨i.val, by simpa only [I.boundary_eq] using i.isLt⟩
  left_inv i := Fin.ext rfl
  right_inv i := Fin.ext rfl

def node (k : ℕ) : Point :=
  if ha : k < b then D.anchorFrame (I.anchorEquiv ⟨k, ha⟩)
  else if hs : k < b + 14 then
    D.centerFrame (I.site ⟨k - b, by omega⟩)
  else if hf : k < b + 14 + f then
    D.frame (D.prepared.toPreparedCover.faceWitness (I.face ⟨k - (b + 14), by omega⟩))
  else (0, 0)

theorem node_anchor (i : Fin b) : I.node i = D.anchorFrame (I.anchorEquiv i) := by
  simp only [node, dite_eq_left i.isLt]

theorem node_site (i : Fin 14) : I.node (b + i) = D.centerFrame (I.site i) := by
  have hnot : ¬ b + i.val < b := by omega
  have hyes : b + i.val < b + 14 := by omega
  simp only [node, dite_eq_right hnot, dite_eq_left hyes, Nat.add_sub_cancel_left]

theorem node_face (i : Fin f) :
    I.node (b + 14 + i) = D.frame (D.prepared.toPreparedCover.faceWitness (I.face i)) := by
  have hnot : ¬ b + 14 + i.val < b := by omega
  have hnot' : ¬ b + 14 + i.val < b + 14 := by omega
  have hyes : b + 14 + i.val < b + 14 + f := by omega
  simp only [node, dite_eq_right hnot, dite_eq_right hnot', dite_eq_left hyes, Nat.add_sub_cancel_left]

theorem node_owner (i : Fin b) :
    I.node (b + i) = D.ownerFrame (I.anchorEquiv i) := by
  rw [I.node_site ⟨i, lt_of_lt_of_le i.isLt I.valid.2.1⟩, I.owner]
  rfl

theorem node_rods : ∀ e ∈ M.edges, length (vsub (I.node e.1) (I.node e.2)) ≤ ρ := by
  intro e he
  apply Geometry.Rod.IndexedRodTable.length_le b 14 M.faces id Prod.mk I.node ρ
    (fun _ _ => rfl) ?_ ?_ ?_ ((Geometry.Rod.IndexedRodTable.mem_orderedEdges _ _ _ _ _ _).mp he)
  · intro i
    rw [I.node_anchor i, I.node_owner i]
    exact (D.anchorFrame_rods (I.anchorEquiv i)).1
  · intro i
    let j : Fin b := ⟨(i.val + 1) % b, Nat.mod_lt _ I.valid.1⟩
    have hnext : I.anchorEquiv j = D.cycle.next (I.anchorEquiv i) := by
      apply Fin.ext
      simp only [anchorEquiv, Equiv.coe_fn_mk, Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next]
      dsimp only [j]
      change (i.val + 1) % b = (i.val + 1) % D.boundaryCount
      rw [I.boundary_eq]
    rw [I.node_anchor i, I.node_owner j, hnext]
    exact (D.anchorFrame_rods (I.anchorEquiv i)).2
  · intro i v hv
    let j : Fin f := ⟨i.val, by simpa only [I.valid.2.2.1] using i.isLt⟩
    have hrow : M.faces[i] = M.face j := by
      change M.faces[i.val] = M.faces[i.val]?.getD []
      rw [List.getElem?_eq_getElem i.isLt]
      rfl
    have hv' : v ∈ M.face j := by simpa only [id_eq, hrow] using hv
    have hsmall : v < 14 :=
      of_decide_eq_true (List.all_eq_true.mp (I.valid.2.2.2 j).2.2 v hv')
    let s : Fin 14 := ⟨v, hsmall⟩
    rw [I.node_face j, I.node_site s]
    exact D.faceFrame_rods (I.face j) ((I.incidence j s).mp hv')

/-- The first full model is built directly from the original physical
centers and canonical Voronoi witnesses, using one common rotation. -/
def realization (hρ : ρ < radiusMajorant) : FullModelRealization D M where
  valid := I.valid
  point := I.node
  turn k := D.liftedTurn k - D.liftedTurn 0
  site := I.site
  face := I.face
  anchor := I.anchorEquiv
  pose := D.frame
  pose_surjective := rotatePoint_surjective (-D.liftedTurn 0)
  pose_norm := sqNorm_rotatePoint (-D.liftedTurn 0)
  pose_sqDist := D.frame_sqDist
  site_node := I.node_site
  face_node := I.node_face
  anchor_node i := I.node_anchor i
  face_incidence := I.incidence
  outer_exact := I.outer_exact
  anchor_phase i := by
    rw [I.node_anchor i, D.anchorFrame_eq]
    rfl
  turn_zero := sub_self _
  turn_period := by
    rw [← I.boundary_eq, D.liftedTurn_period]
    ring
  gap_domain i := by
    have he : (D.liftedTurn (i.val + 1) - D.liftedTurn 0) -
        (D.liftedTurn i.val - D.liftedTurn 0) = D.responsibility (I.anchorEquiv i) := by
      rw [sub_sub_sub_cancel_right]
      exact D.liftedTurn_gap (I.anchorEquiv i)
    rw [he]
    exact ⟨(D.responsibility_pos _).le, (D.responsibility_lt_cap hρ _).le⟩
  rods := I.node_rods

end ActualModelIdentification

end
end DiskCovering.N14.Lower.Classification

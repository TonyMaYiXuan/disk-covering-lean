module

public import DiskCovering.N14.Lower.Classification.ModelRealization

@[expose] public section

/-! A directed normal-form identification is realized in one physical
rotation or reflection. For a positive owner cycle the model anchor i is
the right endpoint of owner i; for a reversed cycle it is the left endpoint.
All sites, all faces and the original cover are retained. -/
namespace DiskCovering.N14.Lower.Classification
open Geometry.Basic (Rotation length length_le_of_sq_le vsub)
open Geometry.UnitDiskVoronoi Geometry.Rod.UnitDiskVoronoi Geometry.Radial.BoundaryPhase Geometry.Rod.BoundaryPhase DiskCovering.N14.Lower.Classification.ModelTransport
noncomputable section

structure OrientedModelIdentification {ρ : ℝ} (D : ActualBoundaryData ρ)
    {b f : ℕ} (M : Model b f) where
  valid : M.Valid
  size : b=10 ∨ b=11
  boundary_eq : D.boundaryCount=b
  site : Fin 14 ≃ Fin D.prepared.m
  face : Fin f ≃ D.prepared.toPreparedCover.Face
  start : Fin D.boundaryCount
  reversed : Bool
  owner : ∀ i : Fin b,
    site ⟨i.val,lt_of_lt_of_le i.isLt valid.2.1⟩ =
      D.cycle.owner ⟨if reversed then (start.val+D.boundaryCount-i.val)%D.boundaryCount
        else (start.val+i.val)%D.boundaryCount,
        by split_ifs <;> exact Nat.mod_lt _ D.cycle.count_pos⟩
  incidence : ∀ (i : Fin f) (v : Fin 14),
    v.val∈M.face i ↔ site v∈(face i).val
  outer_exact : ∀ i : Fin 14,
    i.val<b ↔ site i∈D.prepared.toPreparedCover.boundaryOwners

namespace OrientedModelIdentification
open Geometry.Basic (Rotation length length_le_of_sq_le vsub)
variable {ρ : ℝ} {D : ActualBoundaryData ρ} {b f : ℕ} {M : Model b f}
    (I : OrientedModelIdentification D M)

def ownerIndex (i : Fin b) : Fin D.boundaryCount :=
  ⟨if I.reversed then (I.start.val+D.boundaryCount-i.val)%D.boundaryCount
    else (I.start.val+i.val)%D.boundaryCount,
    by split_ifs <;> exact Nat.mod_lt _ D.cycle.count_pos⟩

def next (i : Fin b) : Fin b := ⟨(i.val+1)%b,Nat.mod_lt _ I.valid.1⟩

def frameMap : CyclicMap D.boundaryCount :=
  ⟨if I.reversed then I.start else D.cycle.next I.start,I.reversed⟩

def anchorMap (i : Fin b) : Fin D.boundaryCount :=
  ⟨I.frameMap.index i.val,I.frameMap.index_lt i.val⟩

def castEquiv : Fin b ≃ Fin D.boundaryCount where
  toFun i := ⟨i.val,by simpa only [I.boundary_eq] using i.isLt⟩
  invFun i := ⟨i.val,by simpa only [I.boundary_eq] using i.isLt⟩
  left_inv i := Fin.ext rfl
  right_inv i := Fin.ext rfl

/-- Only the bounded indexing arithmetic is finite here. No center or
angle configuration is searched or identified by a sampled value. -/
theorem anchorMap_injective : Function.Injective I.anchorMap := by
  intro i j hij
  have hv := congrArg Fin.val hij
  have hs := I.start.isLt
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  rcases I.size with hn|hn <;> cases hr : I.reversed <;>
    simp only [anchorMap,frameMap,Geometry.Rod.BoundaryPhase.CyclicMap.index,hr,Bool.false_eq_true,
      ite_false,ite_true,Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next] at hv <;>
    simp only [I.boundary_eq,hn] at hv hs hi hj <;> omega

def anchorEquiv : Fin b ≃ Fin D.boundaryCount := by
  let g : Fin b→Fin b := I.castEquiv.symm ∘ I.anchorMap
  have hg : Function.Injective g := I.castEquiv.symm.injective.comp I.anchorMap_injective
  exact (Equiv.ofBijective g ⟨hg,Finite.surjective_of_injective hg⟩).trans I.castEquiv

theorem anchorEquiv_apply (i : Fin b) : I.anchorEquiv i=I.anchorMap i := by
  exact I.castEquiv.apply_symm_apply (I.anchorMap i)

theorem index_step (i : Fin b) :
    (I.reversed=false →
      I.anchorMap i=I.ownerIndex (I.next i) ∧
      D.cycle.next (I.ownerIndex i)=I.ownerIndex (I.next i)) ∧
    (I.reversed=true →
      I.anchorMap i=I.ownerIndex i ∧
      D.cycle.next (I.ownerIndex (I.next i))=I.ownerIndex i) := by
  have hs := I.start.isLt
  have hi := i.isLt
  constructor <;> intro hr <;> constructor <;> apply Fin.ext <;>
    simp only [anchorMap,frameMap,ownerIndex,next,Geometry.Rod.BoundaryPhase.CyclicMap.index,hr,
      Bool.false_eq_true,ite_false,ite_true,Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next]
  all_goals
    rcases I.size with hn|hn <;>
      simp only [I.boundary_eq,hn] at hs hi ⊢ <;> omega

def pose : Point→Point := I.frameMap.frame D.liftedTurn

theorem pose_surjective : Function.Surjective I.pose := by
  cases hr : I.reversed
  · let angle := -D.liftedTurn (I.frameMap.shift.val)
    let Q : Rotation := ⟨Real.cos (2*Real.pi*angle),Real.sin (2*Real.pi*angle),
      Real.cos_sq_add_sin_sq _⟩
    intro p
    refine ⟨Q.inverse.apply p,?_⟩
    simp only [pose,Geometry.Rod.BoundaryPhase.CyclicMap.frame,
      show I.frameMap.reversed=false from hr,Bool.false_eq_true,ite_false]
    change rotatePoint angle (Q.inverse.apply p)=p
    exact Q.apply_inverse p
  · intro p
    let q := boundaryPoint (D.liftedTurn I.frameMap.shift.val)
    refine ⟨Geometry.Basic.UnitReflection.apply q p,?_⟩
    simp only [pose,Geometry.Rod.BoundaryPhase.CyclicMap.frame,show I.frameMap.reversed=true from hr,ite_true]
    change Geometry.Basic.UnitReflection.apply q (Geometry.Basic.UnitReflection.apply q p)=p
    exact Geometry.Basic.UnitReflection.involutive q p (boundaryPoint_sqNorm _)

theorem pose_sqDist (p q : Point) : sqDist (I.pose p) (I.pose q)=sqDist p q :=
  I.frameMap.frame_sqDist D.liftedTurn p q

theorem pose_length (p q : Point) :
    length (vsub (I.pose p) (I.pose q))=length (vsub p q) :=
  I.frameMap.frame_length D.liftedTurn p q

def node (k : ℕ) : Point :=
  if ha : k<b then
    I.pose (boundaryPoint (D.cycle.turns (I.anchorEquiv ⟨k,ha⟩).castSucc))
  else if hs : k<b+14 then I.pose (D.prepared.center (I.site ⟨k-b,by omega⟩))
  else if hf : k<b+14+f then
    I.pose (D.prepared.toPreparedCover.faceWitness (I.face ⟨k-(b+14),by omega⟩))
  else (0,0)

theorem node_anchor (i : Fin b) : I.node i=
    I.pose (boundaryPoint (D.cycle.turns (I.anchorEquiv i).castSucc)) := by
  simp only [node,dite_eq_left i.isLt]

theorem node_site (i : Fin 14) :
    I.node (b+i)=I.pose (D.prepared.center (I.site i)) := by
  have hnot : ¬b+i.val<b := by omega
  have hyes : b+i.val<b+14 := by omega
  simp only [node,dite_eq_right hnot,dite_eq_left hyes,Nat.add_sub_cancel_left]

theorem node_face (i : Fin f) :
    I.node (b+14+i)=I.pose (D.prepared.toPreparedCover.faceWitness (I.face i)) := by
  have hnot : ¬b+14+i.val<b := by omega
  have hnot' : ¬b+14+i.val<b+14 := by omega
  have hyes : b+14+i.val<b+14+f := by omega
  simp only [node,dite_eq_right hnot,dite_eq_right hnot',dite_eq_left hyes,Nat.add_sub_cancel_left]

theorem node_anchor_phase (i : Fin b) :
    I.node i=boundaryPoint (I.frameMap.turn D.liftedTurn i.val) := by
  rw [I.node_anchor,I.anchorEquiv_apply]
  rw [← D.liftedTurn_at (I.anchorMap i).castSucc]
  exact I.frameMap.frame_point D.liftedTurn i.val

theorem unframed_anchor_rods (i : Fin b) :
    let p := boundaryPoint (D.cycle.turns (I.anchorMap i).castSucc)
    sqDist p (D.prepared.center (D.cycle.owner (I.ownerIndex i)))≤ρ^2 ∧
    sqDist p (D.prepared.center (D.cycle.owner (I.ownerIndex (I.next i))))≤ρ^2 := by
  dsimp only
  cases hr : I.reversed
  · obtain ⟨ha,hn⟩ := (I.index_step i).1 hr
    have h := (Geometry.Rod.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_rods D.cycle) D.prepared.cover (I.ownerIndex i)
    rw [D.cycle.switch_eq_next_start,hn] at h
    simpa only [ha] using h
  · obtain ⟨ha,hn⟩ := (I.index_step i).2 hr
    have h := (Geometry.Rod.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_rods D.cycle) D.prepared.cover (I.ownerIndex (I.next i))
    rw [D.cycle.switch_eq_next_start,hn] at h
    simpa only [ha] using And.intro h.2 h.1

theorem node_anchor_rods (i : Fin b) :
    length (vsub (I.node i) (I.node (b+i)))≤ρ ∧
      length (vsub (I.node i) (I.node (b+(I.next i).val)))≤ρ := by
  have h := I.unframed_anchor_rods i
  rw [I.node_anchor,I.node_site ⟨i.val,lt_of_lt_of_le i.isLt I.valid.2.1⟩,
    I.node_site ⟨(I.next i).val,lt_of_lt_of_le (I.next i).isLt I.valid.2.1⟩,
    I.owner i,I.owner (I.next i),I.anchorEquiv_apply]
  rw [I.pose_length,I.pose_length]
  exact ⟨length_le_of_sq_le D.prepared.cover.1 h.1,
    length_le_of_sq_le D.prepared.cover.1 h.2⟩

theorem node_rods : ∀ e∈M.edges,length (vsub (I.node e.1) (I.node e.2))≤ρ := by
  intro e he
  apply Geometry.Rod.IndexedRodTable.length_le b 14 M.faces id Prod.mk I.node ρ
    (fun _ _ => rfl) ?_ ?_ ?_ ((Geometry.Rod.IndexedRodTable.mem_orderedEdges _ _ _ _ _ _).mp he)
  · intro i
    exact (I.node_anchor_rods i).1
  · intro i
    exact (I.node_anchor_rods i).2
  · intro i v hv
    let j : Fin f := ⟨i.val,by simpa only [I.valid.2.2.1] using i.isLt⟩
    have hrow : M.faces[i]=M.face j := by
      change M.faces[i]=(M.faces[i.val]?).getD []
      rw [List.getElem?_eq_getElem i.isLt]
      rfl
    have hv' : v∈M.face j := by simpa only [id_eq,hrow] using hv
    have hsmall : v<14 :=
      of_decide_eq_true (List.all_eq_true.mp (I.valid.2.2.2 j).2.2 v hv')
    let s : Fin 14 := ⟨v,hsmall⟩
    rw [I.node_face j,I.node_site s,I.pose_length]
    exact length_le_of_sq_le D.prepared.cover.1
      (D.actual_face_rods (I.face j) ((I.incidence j s).mp hv'))

def realization (hρ : ρ<radiusMajorant) : FullModelRealization D M where
  valid := I.valid
  point := I.node
  turn := I.frameMap.turn D.liftedTurn
  site := I.site
  face := I.face
  anchor := I.anchorEquiv
  pose := I.pose
  pose_surjective := I.pose_surjective
  pose_norm := I.frameMap.frame_norm D.liftedTurn
  pose_sqDist := I.pose_sqDist
  site_node := I.node_site
  face_node := I.node_face
  anchor_node := I.node_anchor
  face_incidence := I.incidence
  outer_exact := I.outer_exact
  anchor_phase := I.node_anchor_phase
  turn_zero := I.frameMap.turn_zero D.liftedTurn
  turn_period := by
    calc
      _ = I.frameMap.turn D.liftedTurn D.boundaryCount :=
        congrArg (I.frameMap.turn D.liftedTurn) I.boundary_eq.symm
      _ = _ := I.frameMap.turn_period D.liftedTurn
  gap_domain i := by
    let j : Fin D.boundaryCount := I.castEquiv i
    have hs := I.frameMap.turn_step D.liftedTurn D.liftedTurn_period j
    have hj : j.val=i.val := rfl
    rw [hj] at hs
    let k : Fin D.boundaryCount := ⟨I.frameMap.gapIndex j,I.frameMap.gapIndex_lt j⟩
    have hg := D.liftedTurn_gap k
    rw [hs,hg]
    exact ⟨(D.responsibility_pos k).le,(D.responsibility_lt_cap hρ k).le⟩
  rods := I.node_rods

end OrientedModelIdentification
end
end DiskCovering.N14.Lower.Classification

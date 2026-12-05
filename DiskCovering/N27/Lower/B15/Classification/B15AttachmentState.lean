module

public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Formats
public import DiskCovering.N27.Lower.B15.Classification.B15AttachmentStateData
public import DiskCovering.N27.Lower.B15.Residual.AttachmentB15Outer

@[expose] public section

/-! Actual completion of the B15 single-attachment outer grammar.  One
global dihedral owner frame transports the complete physical X star.
The original collar color forces its internal OOX edges into one gap,
and the checked finite containment realizes every face of the original
gap-2/3 state with the same owner, shell, and outside labels. -/

namespace DiskCovering.N27.Classification.B15AttachmentState

open Exact UnitDiskVoronoi Residual FiniteDirectedCycles
open B15HighAnnulus B15OneDeepOuter B15AttachmentStateData
open BoundarySourceRealization (FacesRealized)
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 100000

variable {R : ℝ} {C : ActualCompetitor R} {w : Word 10}
variable (D : ActualBoundaryDiagram C (B15HighAnnulus.support w))
variable (r : BoundaryDihedral.Data 15 10)
variable (hr : D.relabel=BoundaryDihedral.toBoundary (by decide) (by decide) (by decide) r)
variable (ha : C.outsideBlock.card=1)

def localVertex (root : Fin 10) (a : Fin 16) : Fin C.siteCount :=
  if h : a.val<15 then D.owner ⟨a.val,h⟩ else D.shell root

theorem localVertex_owner (root : Fin 10) (a : Fin 15) :
    localVertex D root (ownerSlot a)=D.owner a := by
  change (if h : a.val < 15 then D.owner ⟨a.val,h⟩ else D.shell root) = D.owner a
  rw [dite_eq_left a.isLt]

theorem localVertex_root (root : Fin 10) : localVertex D root 15=D.shell root := by
  norm_num [localVertex]

include hr in
theorem local_binding (a : Fin 5) :
    localVertex D (AttachmentDiagram.root D ha)
      (localMap r.ownerReverse r.ownerBase (AttachmentB15Star.start C D.owner_count ha) a)=
      AttachmentB15Star.vertex C D.owner_count ha a := by
  by_cases h : a.val<4
  · rw [localMap,dite_eq_left h,localVertex_owner,
      B15HighAnnulus.owner_binding D (by decide) r hr,
      AttachmentB15Star.vertex,dite_eq_left h]
    have hinv := (BoundaryDihedral.ownerEquiv (by decide : 15≤17) r).apply_symm_apply
      (Residual.AttachmentB15Data.owner (AttachmentB15Star.start C D.owner_count ha) ⟨a.val,h⟩)
    exact congrArg (FifteenOwnerEars.site C D.count) hinv
  · rw [localMap,dite_eq_right h,localVertex_root,AttachmentB15Star.vertex,dite_eq_right h,
      NoChordDiagram.shell_binding,AttachmentDiagram.root,Equiv.apply_symm_apply]
    rfl

theorem present_mem (e : EarChoice) (a : Fin 15) : a∈present e ↔ e≠some a := by
  cases e <;> simp [present,eq_comm]

include hr in
theorem ear_transport (e : EarChoice) (he : ActiveDiagram.activeSet D=present e) :
    e=transportEar r.ownerReverse r.ownerBase (AttachmentB15Star.ear C D.owner_count) := by
  have heq (a : Fin 15) : e=some a ↔
      AttachmentB15Star.ear C D.owner_count=some (BoundaryDihedral.owner r a) := by
    have hactive : e≠some a ↔ ¬FifteenOwnerEars.Ear C D.count (BoundaryDihedral.owner r a) := by
      rw [← present_mem,← he,ActiveDiagram.activeSet_iff_nonowner,
        B15HighAnnulus.owner_binding D (by decide) r hr]
      exact FifteenOwnerEars.has_nonowner_neighbor_iff C D.count _
    have hnot := not_congr hactive
    simpa only [not_not,AttachmentB15Star.ear_eq_some] using hnot
  cases hraw : AttachmentB15Star.ear C D.owner_count with
  | none =>
      cases he' : e with
      | none => simp only [transportEar,Option.map_none]
      | some a =>
          have hh := (heq a).mp he'
          rw [hraw] at hh
          cases hh
  | some a =>
      let b := (BoundaryDihedral.ownerEquiv (by decide : 15≤17) r).symm a
      have hb : BoundaryDihedral.owner r b=a :=
        (BoundaryDihedral.ownerEquiv (by decide : 15≤17) r).apply_symm_apply a
      have heb : e=some b := (heq b).mpr (by rw [hb];exact hraw)
      rw [transportEar,Option.map_some]
      exact heb

include hr in
theorem shape_mem_iff (e : EarChoice) (p : Shape)
    (hset : (shapeChain e p).toFinset=
      (AttachmentB15Star.chain C D.owner_count ha).toFinset.image
        (BoundaryDihedral.inverse r.ownerReverse r.ownerBase)) (a : Fin 15) :
    a∈shapeChain e p ↔ VoronoiAdjacent C.centers (AttachmentBoundary.outside C ha) (D.owner a) := by
  rw [← List.mem_toFinset,hset]
  constructor
  · intro ha'
    obtain ⟨b,hb,hba⟩ := Finset.mem_image.mp ha'
    have hx := (AttachmentB15Star.mem_chain C D.owner_count ha b).mp (List.mem_toFinset.mp hb)
    rw [B15HighAnnulus.owner_binding D (by decide) r hr]
    have howner : BoundaryDihedral.owner r a=b := by
      rw [← hba]
      exact (BoundaryDihedral.ownerEquiv (by decide : 15≤17) r).apply_symm_apply b
    rw [howner]
    exact hx
  · intro hx
    rw [B15HighAnnulus.owner_binding D (by decide) r hr] at hx
    refine Finset.mem_image.mpr ⟨BoundaryDihedral.owner r a,?_,?_⟩
    · exact List.mem_toFinset.mpr ((AttachmentB15Star.mem_chain C D.owner_count ha _).mpr hx)
    · exact (BoundaryDihedral.ownerEquiv (by decide : 15≤17) r).symm_apply_apply a

variable (vertex : Fin 27 → Fin C.siteCount)
variable (ho : ∀ a,vertex (ownerLabel a)=D.owner a)
variable (hs : ∀ j,vertex (shellLabel (by decide : 10≤11) j)=D.shell j)
variable (hx : vertex 25=AttachmentBoundary.outside C ha)

include ho hs in
theorem vertex_label (root : Fin 10) (a : Fin 16) :
    vertex (label root a)=localVertex D root a := by
  by_cases h : a.val<15
  · have he : label root a=ownerLabel ⟨a.val,h⟩ := by
      apply Fin.ext
      change (if a.val < 15 then a.val else 15 + root.val) = a.val
      exact ite_eq_left h
    rw [he,ho,localVertex,dite_eq_left h]
  · have he : label root a=shellLabel (by decide : 10≤11) root := by
      apply Fin.ext
      change (if a.val < 15 then a.val else 15 + root.val) = 15 + root.val
      exact ite_eq_right h
    rw [he,hs,localVertex,dite_eq_right h]

private theorem rotate_triple {α : Type} [DecidableEq α] (a b c : α) :
    ({a,b,c} : Finset α) = {b,c,a} := by
  rw [Finset.insert_comm a b,Finset.pair_comm a c]

include hr ho hs hx in
theorem shape_faces_realized (e : EarChoice) (p : Shape)
    (hedges : ∀ q∈pairs (shapeBoundary e p++(shapeBoundary e p).take 1),
      ∃ a b : Fin 5,a∈Residual.AttachmentB15Data.live (AttachmentB15Star.alive C D.owner_count ha) ∧
        b∈Residual.AttachmentB15Data.live (AttachmentB15Star.alive C D.owner_count ha) ∧
        localMap r.ownerReverse r.ownerBase (AttachmentB15Star.start C D.owner_count ha) a=q.1 ∧
        localMap r.ownerReverse r.ownerBase (AttachmentB15Star.start C D.owner_count ha) b=q.2 ∧
        Residual.AttachmentB15Data.adjacent (AttachmentB15Star.start C D.owner_count ha)
          (AttachmentB15Star.ear C D.owner_count) (AttachmentB15Star.rootEdge C D.owner_count ha) a b) :
    FacesRealized C vertex (shapeFaces (AttachmentDiagram.root D ha) e p) := by
  intro F hF
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hF)
  obtain ⟨a,b,ha',hb',hqa,hqb,hab⟩ := hedges q hq
  have hxa : VoronoiAdjacent C.centers (AttachmentBoundary.outside C ha)
      (AttachmentB15Star.vertex C D.owner_count ha a) := by
    unfold Residual.AttachmentB15Data.live at ha'
    have hh := (Finset.mem_filter.mp ha').2
    unfold AttachmentB15Star.alive at hh
    exact of_decide_eq_true hh
  have hxb : VoronoiAdjacent C.centers (AttachmentBoundary.outside C ha)
      (AttachmentB15Star.vertex C D.owner_count ha b) := by
    unfold Residual.AttachmentB15Data.live at hb'
    have hh := (Finset.mem_filter.mp hb').2
    unfold AttachmentB15Star.alive at hh
    exact of_decide_eq_true hh
  have hab' := (AttachmentB15Star.adjacent_iff C D.owner_count ha a b).mp hab
  obtain ⟨f,hf⟩ := C.clique_has_actual_face hxa hab' (voronoiDualGraph_symmetric C.centers hxb)
  apply B15HighAnnulus.triple_realized vertex
    (label (AttachmentDiagram.root D ha) q.1) (label (AttachmentDiagram.root D ha) q.2) 25 f
  rw [vertex_label D vertex ho hs,vertex_label D vertex ho hs,hx,
    ← hqa,← hqb,local_binding D r hr ha,local_binding D r hr ha]
  exact hf.trans (rotate_triple _ _ _)

include ho in
theorem ear_faces_realized (e : EarChoice) (hear : B15HighAnnulus.EarRealized D e) :
    FacesRealized C vertex (earFaces e) := by
  intro F hF
  cases e with
  | none => exact False.elim (Finset.notMem_empty _ hF)
  | some a =>
      have hFe : F={(prevOwner a).val,a.val,(nextOwner a).val} := Finset.mem_singleton.mp hF
      subst F
      obtain ⟨f,hf⟩ := hear
      apply B15HighAnnulus.triple_realized vertex
        (ownerLabel (prevOwner a)) (ownerLabel a) (ownerLabel (nextOwner a)) f
      simpa only [ho] using hf

include hr ho hs hx in
/-- Arbitrary checked word version.  Both finite checks below have closed
providers for every one of the original 2967 words. -/
theorem actual
    (hformat : B15HighAnnulus.format (by decide : 0<10) w=true)
    (hstate : B15AttachmentStateData.format w=true) :
    ∃ s∈states (by decide : 0<10) w,FacesRealized C vertex (outerFaces w s) := by
  obtain ⟨e,he,hear⟩ := B15HighAnnulus.actual_choice D (by decide : 10≤11) r hr
  have heTransport := ear_transport D r hr e he
  obtain ⟨p,hp⟩ := B15AttachmentStateData.normalize r.ownerReverse r.ownerBase
    (AttachmentB15Star.start C D.owner_count ha) (AttachmentB15Star.ear C D.owner_count)
    (AttachmentB15Star.alive C D.owner_count ha) (AttachmentB15Star.rootEdge C D.owner_count ha)
    (AttachmentB15Star.valid C D.owner_count ha)
  dsimp only [Normalized] at hp
  rw [← heTransport] at hp
  have hset : (shapeChain e p).toFinset=
      (AttachmentB15Star.chain C D.owner_count ha).toFinset.image
        (BoundaryDihedral.inverse r.ownerReverse r.ownerBase) := hp.2.1
  have hshape := shape_mem_iff D r hr ha e p hset
  have hused := B15HighAnnulus.used_ge_six (by decide : 0<10) hformat
  have hcolor := B15HighAnnulus.actual_color_check D (by decide : 0<10) e he hformat
  have houter : ∀ i : Fin (present e).card,∃ f : C.Face,
      f.val={D.owner (subsetOrder (present e) i),
        D.owner (subsetOrder (present e) (finRotate (present e).card i)),
        D.shell (color (by decide : 0<10) (present e) w i)} ∨
      (f.val={D.owner (subsetOrder (present e) i),
        D.owner (subsetOrder (present e) (finRotate (present e).card i)),
        AttachmentBoundary.outside C ha} ∧
        color (by decide : 0<10) (present e) w i=AttachmentDiagram.root D ha) := by
    have h := fun i => AttachmentB15Outer.outer_face D ha hused
      (color (by decide : 0<10) (ActiveDiagram.activeSet D) w) hcolor i
    simp only [ActiveDiagram.embed] at h
    rw [← he]
    exact h
  have hforce : ∀ i : Fin (present e).card,∀ f : C.Face,
      f.val={D.owner (subsetOrder (present e) i),
        D.owner (subsetOrder (present e) (finRotate (present e).card i)),
        AttachmentBoundary.outside C ha} →
      color (by decide : 0<10) (present e) w i=AttachmentDiagram.root D ha := by
    have h := fun i f hf => AttachmentB15Outer.color_of_attachment_face D ha hused
      (color (by decide : 0<10) (ActiveDiagram.activeSet D) w) hcolor i f hf
    simp only [ActiveDiagram.embed] at h
    rw [← he]
    exact h
  have hcard : 6≤(present e).card := by rw [← he];exact ActiveDiagram.active_ge_six D hused
  have hready : Ready w e p (AttachmentDiagram.root D ha) := by
    refine ⟨B15HighAnnulus.good_support D e he,hp.1,?_⟩
    intro i hi
    have hxa := (hshape _).mp hi.1
    have hxb := (hshape _).mp hi.2
    obtain ⟨f,hf⟩ := houter i
    have hab : VoronoiAdjacent C.centers (D.owner (subsetOrder (present e) i))
        (D.owner (subsetOrder (present e) (finRotate (present e).card i))) := by
      apply C.face_adjacency f ?_ ?_ ?_
      · rcases hf with hf|⟨hf,_⟩ <;> rw [hf] <;> simp
      · rcases hf with hf|⟨hf,_⟩ <;> rw [hf] <;> simp
      · intro h
        have hi := (subsetOrder (present e)).injective (D.owner_injective h)
        exact FiniteCyclicList.rotate_ne (by omega) i hi.symm
    obtain ⟨g,hg⟩ := C.clique_has_actual_face hxa hab (voronoiDualGraph_symmetric C.centers hxb)
    exact hforce i g (hg.trans (rotate_triple _ _ _))
  obtain ⟨s,hsState,_hsear,hsub⟩ := B15AttachmentStateData.complete w hstate e p
    (AttachmentDiagram.root D ha) hready
  refine ⟨s,hsState,?_⟩
  have hsup := B15HighAnnulus.support_realized D (by decide : 10≤11) vertex ho hs
  have hfan := shape_faces_realized D r hr ha vertex ho hs hx e p hp.2.2
  have hearFaces := ear_faces_realized D vertex ho e hear
  intro F hF
  have hm := hsub hF
  rcases Finset.mem_union.mp hm with hm|hm
  · rcases Finset.mem_union.mp hm with hm|hm
    · rcases Finset.mem_union.mp hm with hm|hm
      · exact hsup F hm
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hm
        have hnot := (Finset.mem_filter.mp hi).2
        obtain ⟨f,hf⟩ := houter i
        rcases hf with hS|⟨hX,_⟩
        · apply B15HighAnnulus.triple_realized vertex
            (ownerLabel (subsetOrder (present e) i))
            (ownerLabel (subsetOrder (present e) (finRotate (present e).card i)))
            (shellLabel (by decide : 10≤11) (color (by decide) (present e) w i)) f
          simpa only [ho,hs] using hS
        · exfalso
          apply hnot
          constructor
          all_goals apply (hshape _).mpr
          all_goals apply C.face_adjacency f
          all_goals first | (rw [hX];simp) |
            (intro h;exact AttachmentBoundary.outside_nonowner C ha (h.symm ▸ D.owner_mem _))
    · exact hfan F hm
  · exact hearFaces F hm

/-- Original catalogue entry with every finite-format obligation
discharged on the actual data.  The only labels supplied by the caller
are the one already fixed actual boundary diagram and physical vertex map. -/
theorem ten_actual (i : Fin 2967)
    (D : ActualBoundaryDiagram C (B15HighAnnulus.support
      (B15TenOrderedSupportData.table.word 3 i)))
    (r : BoundaryDihedral.Data 15 10)
    (hr : D.relabel=BoundaryDihedral.toBoundary (of_decide_eq_true (rfl : decide ((15 : Nat) ≤ 17) = true))
      (of_decide_eq_true (rfl : decide ((3 : Nat) ≤ 15) = true)) (of_decide_eq_true (rfl : decide ((10 : Nat) ≤ 17) = true)) r)
    (ha : C.outsideBlock.card=1) (vertex : Fin 27 → Fin C.siteCount)
    (ho : ∀ a,vertex (ownerLabel a)=D.owner a)
    (hs : ∀ j,vertex (shellLabel (Nat.le_succ 10) j)=D.shell j)
    (hx : vertex 25=AttachmentBoundary.outside C ha) :
    ∃ s∈states (Nat.zero_lt_succ 9) (B15TenOrderedSupportData.table.word 3 i),
      FacesRealized C vertex (outerFaces (B15TenOrderedSupportData.table.word 3 i) s) := by
  have checked := B15SingleTen.Formats.each i
  unfold B15SingleTen.atFormat at checked
  obtain ⟨hformat,hstate⟩ := Bool.and_eq_true_iff.mp checked
  exact actual (w := B15TenOrderedSupportData.table.word 3 i) D r hr ha vertex ho hs hx hformat hstate

end
end DiskCovering.N27.Classification.B15AttachmentState

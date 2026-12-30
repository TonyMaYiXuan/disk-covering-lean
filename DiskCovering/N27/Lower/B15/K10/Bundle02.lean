module

public import DiskCovering.N27.Lower.B15.K10.Single.Bundle01
public import DiskCovering.N27.Lower.B15.K10.AttachmentStateData
public import DiskCovering.N27.Lower.B15.Elimination.Bundle02
public import DiskCovering.N27.Lower.B15.K10.CoreChecks.Part00
public import DiskCovering.N27.Lower.B15.K10.CoreChecks.Part01
public import DiskCovering.N27.Lower.B15.K10.CoreChecks.Part02
public import DiskCovering.N27.Lower.B15.K10.CoreChecks.Part03
public import DiskCovering.N27.Lower.B15.K10.CoreChecks.Part04
public import DiskCovering.N27.Lower.B15.K10.CoreChecks.Part05
public import DiskCovering.N27.Lower.B15.K10.CoreChecks.Part06
public import DiskCovering.N27.Lower.B15.K10.FrontChecks.Part00
public import DiskCovering.N27.Lower.B15.K10.FrontChecks.Part01
public import DiskCovering.N27.Lower.B15.K10.FrontChecks.Part02
public import DiskCovering.N27.Lower.B15.K10.SourceChecks.Part00
public import DiskCovering.N27.Lower.B15.K10.SourceChecks.Part01
public import DiskCovering.N27.Lower.B15.K10.LayerData
public import DiskCovering.N27.Lower.B15.K10.SpanCheck
public import DiskCovering.N27.Lower.B15.Elimination.TenSupportClassification
public import DiskCovering.N27.Lower.Classification.Bundle07

@[expose] public section

section
/-! Actual completion of the B15 single-attachment outer grammar.  One
global dihedral owner frame transports the complete physical X star.
The original collar color forces its internal OOX edges into one gap,
and the checked finite containment realizes every face of the original
gap-2/3 state with the same owner, shell, and outside labels. -/

namespace DiskCovering.N27.Lower.B15.K10.Classification.B15AttachmentState
open DiskCovering.N27.Lower.Classification (ActualBoundaryDiagram ActualCompetitor)

open DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N27.Lower.Residual DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus OneDeep.Classification.B15OneDeepOuter DiskCovering.N27.Lower.B15.K10.Classification.B15AttachmentStateData
open DiskCovering.N27.Lower.Classification.BoundarySourceRealization (FacesRealized)
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 100000

variable {R : ℝ} {C : ActualCompetitor R} {w : Word 10}
variable (D : ActualBoundaryDiagram C (DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.support w))
variable (r : DiskCovering.N27.Lower.Exact.BoundaryDihedral.Data 15 10)
variable (hr : D.relabel=DiskCovering.N27.Lower.Exact.BoundaryDihedral.toBoundary (by decide) (by decide) (by decide) r)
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
    localVertex D (Residual.AttachmentDiagram.root D ha)
      (localMap r.ownerReverse r.ownerBase (Elimination.Residual.AttachmentB15Star.start C D.owner_count ha) a)=
      Elimination.Residual.AttachmentB15Star.vertex C D.owner_count ha a := by
  by_cases h : a.val<4
  · rw [localMap,dite_eq_left h,localVertex_owner,
      DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.owner_binding D (by decide) r hr,
      Elimination.Residual.AttachmentB15Star.vertex,dite_eq_left h]
    have hinv := (DiskCovering.N27.Lower.Exact.BoundaryDihedral.ownerEquiv (by decide : 15≤17) r).apply_symm_apply
      (Elimination.Residual.AttachmentB15Data.owner (Elimination.Residual.AttachmentB15Star.start C D.owner_count ha) ⟨a.val,h⟩)
    exact congrArg (DiskCovering.N27.Lower.B15.Classification.FifteenOwnerEars.site C D.count) hinv
  · rw [localMap,dite_eq_right h,localVertex_root,Elimination.Residual.AttachmentB15Star.vertex,dite_eq_right h,
      Residual.NoChordDiagram.shell_binding,Residual.AttachmentDiagram.root,Equiv.apply_symm_apply]
    rfl

theorem present_mem (e : EarChoice) (a : Fin 15) : a∈present e ↔ e≠some a := by
  cases e <;> simp [present,eq_comm]

include hr in
theorem ear_transport (e : EarChoice) (he : Residual.ActiveDiagram.activeSet D=present e) :
    e=transportEar r.ownerReverse r.ownerBase (Elimination.Residual.AttachmentB15Star.ear C D.owner_count) := by
  have heq (a : Fin 15) : e=some a ↔
      Elimination.Residual.AttachmentB15Star.ear C D.owner_count=some (DiskCovering.N27.Lower.Exact.BoundaryDihedral.owner r a) := by
    have hactive : e≠some a ↔ ¬DiskCovering.N27.Lower.B15.Classification.FifteenOwnerEars.Ear C D.count (DiskCovering.N27.Lower.Exact.BoundaryDihedral.owner r a) := by
      rw [← present_mem,← he,Residual.ActiveDiagram.activeSet_iff_nonowner,
        DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.owner_binding D (by decide) r hr]
      exact DiskCovering.N27.Lower.B15.Classification.FifteenOwnerEars.has_nonowner_neighbor_iff C D.count _
    have hnot := not_congr hactive
    simpa only [not_not,Elimination.Residual.AttachmentB15Star.ear_eq_some] using hnot
  cases hraw : Elimination.Residual.AttachmentB15Star.ear C D.owner_count with
  | none =>
      cases he' : e with
      | none => simp only [transportEar,Option.map_none]
      | some a =>
          have hh := (heq a).mp he'
          rw [hraw] at hh
          cases hh
  | some a =>
      let b := (DiskCovering.N27.Lower.Exact.BoundaryDihedral.ownerEquiv (by decide : 15≤17) r).symm a
      have hb : DiskCovering.N27.Lower.Exact.BoundaryDihedral.owner r b=a :=
        (DiskCovering.N27.Lower.Exact.BoundaryDihedral.ownerEquiv (by decide : 15≤17) r).apply_symm_apply a
      have heb : e=some b := (heq b).mpr (by rw [hb];exact hraw)
      rw [transportEar,Option.map_some]
      exact heb

include hr in
theorem shape_mem_iff (e : EarChoice) (p : Shape)
    (hset : (shapeChain e p).toFinset=
      (Elimination.Residual.AttachmentB15Star.chain C D.owner_count ha).toFinset.image
        (DiskCovering.N27.Lower.Exact.BoundaryDihedral.inverse r.ownerReverse r.ownerBase)) (a : Fin 15) :
    a∈shapeChain e p ↔ VoronoiAdjacent C.centers (Residual.AttachmentBoundary.outside C ha) (D.owner a) := by
  rw [← List.mem_toFinset,hset]
  constructor
  · intro ha'
    obtain ⟨b,hb,hba⟩ := Finset.mem_image.mp ha'
    have hx := (Elimination.Residual.AttachmentB15Star.mem_chain C D.owner_count ha b).mp (List.mem_toFinset.mp hb)
    rw [DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.owner_binding D (by decide) r hr]
    have howner : DiskCovering.N27.Lower.Exact.BoundaryDihedral.owner r a=b := by
      rw [← hba]
      exact (DiskCovering.N27.Lower.Exact.BoundaryDihedral.ownerEquiv (by decide : 15≤17) r).apply_symm_apply b
    rw [howner]
    exact hx
  · intro hx
    rw [DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.owner_binding D (by decide) r hr] at hx
    refine Finset.mem_image.mpr ⟨DiskCovering.N27.Lower.Exact.BoundaryDihedral.owner r a,?_,?_⟩
    · exact List.mem_toFinset.mpr ((Elimination.Residual.AttachmentB15Star.mem_chain C D.owner_count ha _).mpr hx)
    · exact (DiskCovering.N27.Lower.Exact.BoundaryDihedral.ownerEquiv (by decide : 15≤17) r).symm_apply_apply a

variable (vertex : Fin 27 → Fin C.siteCount)
variable (ho : ∀ a,vertex (ownerLabel a)=D.owner a)
variable (hs : ∀ j,vertex (shellLabel (by decide : 10≤11) j)=D.shell j)
variable (hx : vertex 25=Residual.AttachmentBoundary.outside C ha)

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
      ∃ a b : Fin 5,a∈Elimination.Residual.AttachmentB15Data.live (Elimination.Residual.AttachmentB15Star.alive C D.owner_count ha) ∧
        b∈Elimination.Residual.AttachmentB15Data.live (Elimination.Residual.AttachmentB15Star.alive C D.owner_count ha) ∧
        localMap r.ownerReverse r.ownerBase (Elimination.Residual.AttachmentB15Star.start C D.owner_count ha) a=q.1 ∧
        localMap r.ownerReverse r.ownerBase (Elimination.Residual.AttachmentB15Star.start C D.owner_count ha) b=q.2 ∧
        Elimination.Residual.AttachmentB15Data.adjacent (Elimination.Residual.AttachmentB15Star.start C D.owner_count ha)
          (Elimination.Residual.AttachmentB15Star.ear C D.owner_count) (Elimination.Residual.AttachmentB15Star.rootEdge C D.owner_count ha) a b) :
    FacesRealized C vertex (shapeFaces (Residual.AttachmentDiagram.root D ha) e p) := by
  intro F hF
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hF)
  obtain ⟨a,b,ha',hb',hqa,hqb,hab⟩ := hedges q hq
  have hxa : VoronoiAdjacent C.centers (Residual.AttachmentBoundary.outside C ha)
      (Elimination.Residual.AttachmentB15Star.vertex C D.owner_count ha a) := by
    unfold Elimination.Residual.AttachmentB15Data.live at ha'
    have hh := (Finset.mem_filter.mp ha').2
    unfold Elimination.Residual.AttachmentB15Star.alive at hh
    exact of_decide_eq_true hh
  have hxb : VoronoiAdjacent C.centers (Residual.AttachmentBoundary.outside C ha)
      (Elimination.Residual.AttachmentB15Star.vertex C D.owner_count ha b) := by
    unfold Elimination.Residual.AttachmentB15Data.live at hb'
    have hh := (Finset.mem_filter.mp hb').2
    unfold Elimination.Residual.AttachmentB15Star.alive at hh
    exact of_decide_eq_true hh
  have hab' := (Elimination.Residual.AttachmentB15Star.adjacent_iff C D.owner_count ha a b).mp hab
  obtain ⟨f,hf⟩ := C.clique_has_actual_face hxa hab' (voronoiDualGraph_symmetric C.centers hxb)
  apply DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.triple_realized vertex
    (label (Residual.AttachmentDiagram.root D ha) q.1) (label (Residual.AttachmentDiagram.root D ha) q.2) 25 f
  rw [vertex_label D vertex ho hs,vertex_label D vertex ho hs,hx,
    ← hqa,← hqb,local_binding D r hr ha,local_binding D r hr ha]
  exact hf.trans (rotate_triple _ _ _)

include ho in
theorem ear_faces_realized (e : EarChoice) (hear : DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.EarRealized D e) :
    FacesRealized C vertex (earFaces e) := by
  intro F hF
  cases e with
  | none => exact False.elim (Finset.notMem_empty _ hF)
  | some a =>
      have hFe : F={(prevOwner a).val,a.val,(nextOwner a).val} := Finset.mem_singleton.mp hF
      subst F
      obtain ⟨f,hf⟩ := hear
      apply DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.triple_realized vertex
        (ownerLabel (prevOwner a)) (ownerLabel a) (ownerLabel (nextOwner a)) f
      simpa only [ho] using hf

include hr ho hs hx in
/-- Arbitrary checked word version.  Both finite checks below have closed
providers for every one of the original 2967 words. -/
theorem actual
    (hformat : DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.format (by decide : 0<10) w=true)
    (hstate : DiskCovering.N27.Lower.B15.K10.Classification.B15AttachmentStateData.format w=true) :
    ∃ s∈states (by decide : 0<10) w,FacesRealized C vertex (outerFaces w s) := by
  obtain ⟨e,he,hear⟩ := DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.actual_choice D (by decide : 10≤11) r hr
  have heTransport := ear_transport D r hr e he
  obtain ⟨p,hp⟩ := DiskCovering.N27.Lower.B15.K10.Classification.B15AttachmentStateData.normalize r.ownerReverse r.ownerBase
    (Elimination.Residual.AttachmentB15Star.start C D.owner_count ha) (Elimination.Residual.AttachmentB15Star.ear C D.owner_count)
    (Elimination.Residual.AttachmentB15Star.alive C D.owner_count ha) (Elimination.Residual.AttachmentB15Star.rootEdge C D.owner_count ha)
    (Elimination.Residual.AttachmentB15Star.valid C D.owner_count ha)
  dsimp only [Normalized] at hp
  rw [← heTransport] at hp
  have hset : (shapeChain e p).toFinset=
      (Elimination.Residual.AttachmentB15Star.chain C D.owner_count ha).toFinset.image
        (DiskCovering.N27.Lower.Exact.BoundaryDihedral.inverse r.ownerReverse r.ownerBase) := hp.2.1
  have hshape := shape_mem_iff D r hr ha e p hset
  have hused := DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.used_ge_six (by decide : 0<10) hformat
  have hcolor := DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.actual_color_check D (by decide : 0<10) e he hformat
  have houter : ∀ i : Fin (present e).card,∃ f : C.Face,
      f.val={D.owner (subsetOrder (present e) i),
        D.owner (subsetOrder (present e) (finRotate (present e).card i)),
        D.shell (color (by decide : 0<10) (present e) w i)} ∨
      (f.val={D.owner (subsetOrder (present e) i),
        D.owner (subsetOrder (present e) (finRotate (present e).card i)),
        Residual.AttachmentBoundary.outside C ha} ∧
        color (by decide : 0<10) (present e) w i=Residual.AttachmentDiagram.root D ha) := by
    have h := fun i => Elimination.Residual.AttachmentB15Outer.outer_face D ha hused
      (color (by decide : 0<10) (Residual.ActiveDiagram.activeSet D) w) hcolor i
    simp only [Residual.ActiveDiagram.embed] at h
    rw [← he]
    exact h
  have hforce : ∀ i : Fin (present e).card,∀ f : C.Face,
      f.val={D.owner (subsetOrder (present e) i),
        D.owner (subsetOrder (present e) (finRotate (present e).card i)),
        Residual.AttachmentBoundary.outside C ha} →
      color (by decide : 0<10) (present e) w i=Residual.AttachmentDiagram.root D ha := by
    have h := fun i f hf => Elimination.Residual.AttachmentB15Outer.color_of_attachment_face D ha hused
      (color (by decide : 0<10) (Residual.ActiveDiagram.activeSet D) w) hcolor i f hf
    simp only [Residual.ActiveDiagram.embed] at h
    rw [← he]
    exact h
  have hcard : 6≤(present e).card := by rw [← he];exact Residual.ActiveDiagram.active_ge_six D hused
  have hready : Ready w e p (Residual.AttachmentDiagram.root D ha) := by
    refine ⟨DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.good_support D e he,hp.1,?_⟩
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
        exact DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by omega) i hi.symm
    obtain ⟨g,hg⟩ := C.clique_has_actual_face hxa hab (voronoiDualGraph_symmetric C.centers hxb)
    exact hforce i g (hg.trans (rotate_triple _ _ _))
  obtain ⟨s,hsState,_hsear,hsub⟩ := DiskCovering.N27.Lower.B15.K10.Classification.B15AttachmentStateData.complete w hstate e p
    (Residual.AttachmentDiagram.root D ha) hready
  refine ⟨s,hsState,?_⟩
  have hsup := DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.support_realized D (by decide : 10≤11) vertex ho hs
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
        · apply DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.triple_realized vertex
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
            (intro h;exact Residual.AttachmentBoundary.outside_nonowner C ha (h.symm ▸ D.owner_mem _))
    · exact hfan F hm
  · exact hearFaces F hm

/-- Original catalogue entry with every finite-format obligation
discharged on the actual data.  The only labels supplied by the caller
are the one already fixed actual boundary diagram and physical vertex map. -/
theorem ten_actual (i : Fin 2967)
    (D : ActualBoundaryDiagram C (DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.support
      (DiskCovering.N27.Lower.B15.K10.Classification.B15TenOrderedSupportData.table.word 3 i)))
    (r : DiskCovering.N27.Lower.Exact.BoundaryDihedral.Data 15 10)
    (hr : D.relabel=DiskCovering.N27.Lower.Exact.BoundaryDihedral.toBoundary (of_decide_eq_true (rfl : decide ((15 : Nat) ≤ 17) = true))
      (of_decide_eq_true (rfl : decide ((3 : Nat) ≤ 15) = true)) (of_decide_eq_true (rfl : decide ((10 : Nat) ≤ 17) = true)) r)
    (ha : C.outsideBlock.card=1) (vertex : Fin 27 → Fin C.siteCount)
    (ho : ∀ a,vertex (ownerLabel a)=D.owner a)
    (hs : ∀ j,vertex (shellLabel (Nat.le_succ 10) j)=D.shell j)
    (hx : vertex 25=Residual.AttachmentBoundary.outside C ha) :
    ∃ s∈states (Nat.zero_lt_succ 9) (DiskCovering.N27.Lower.B15.K10.Classification.B15TenOrderedSupportData.table.word 3 i),
      FacesRealized C vertex (outerFaces (DiskCovering.N27.Lower.B15.K10.Classification.B15TenOrderedSupportData.table.word 3 i) s) := by
  have checked := Single.Classification.B15SingleTen.Formats.each i
  unfold Single.Classification.B15SingleTen.atFormat at checked
  obtain ⟨hformat,hstate⟩ := Bool.and_eq_true_iff.mp checked
  exact actual (w := DiskCovering.N27.Lower.B15.K10.Classification.B15TenOrderedSupportData.table.word 3 i) D r hr ha vertex ho hs hx hformat hstate

end
end DiskCovering.N27.Lower.B15.K10.Classification.B15AttachmentState
end

section
namespace DiskCovering.N27.Lower.B15.K10.Classification.B15TenLayerData

theorem all_core (s : Fin 1832) : DiskCovering.N27.Lower.B15.K10.Classification.B15TenSharedCoverage.gate table s = true := by
  have blocks : ∀ b : Fin 77, DiskCovering.Exact.Certificate.FiniteRangeCheck.check CoreChecks.Classification.B15TenCoreChecks.gate (b.val*24) 24 = true := by
    intro b
    fin_cases b
    · exact CoreChecks.Classification.B15TenCoreChecks.Block000.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block001.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block002.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block003.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block004.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block005.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block006.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block007.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block008.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block009.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block010.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block011.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block012.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block013.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block014.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block015.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block016.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block017.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block018.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block019.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block020.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block021.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block022.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block023.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block024.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block025.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block026.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block027.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block028.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block029.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block030.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block031.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block032.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block033.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block034.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block035.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block036.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block037.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block038.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block039.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block040.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block041.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block042.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block043.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block044.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block045.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block046.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block047.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block048.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block049.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block050.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block051.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block052.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block053.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block054.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block055.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block056.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block057.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block058.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block059.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block060.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block061.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block062.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block063.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block064.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block065.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block066.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block067.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block068.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block069.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block070.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block071.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block072.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block073.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block074.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block075.checked
    · exact CoreChecks.Classification.B15TenCoreChecks.Block076.checked
  exact DiskCovering.Exact.Certificate.FiniteRangeCheck.all_of_blocks CoreChecks.Classification.B15TenCoreChecks.gate 24 77 (by decide) (by decide) blocks s

end DiskCovering.N27.Lower.B15.K10.Classification.B15TenLayerData
end

section
namespace DiskCovering.N27.Lower.B15.K10.Classification.B15TenLayerData
open DiskCovering.N27.Lower.Residual

/-- All original states are retained. The shared checker theorem derives
pointwise validity from the complete contiguous range of checked blocks. -/
theorem all_front : ∀ w : Fin 2967, Elimination.Residual.B15TenAnnulus.formatBlock w=true ∧ table.frontCheck w=true := by
  have hblocks : ∀ b : Fin 47,
      DiskCovering.Exact.Certificate.FiniteRangeCheck.check FrontChecks.Classification.B15TenFrontChecks.gate (b.val*64) 64 = true := by
    intro b
    fin_cases b
    · exact FrontChecks.Classification.B15TenFrontChecks.Block000.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block001.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block002.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block003.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block004.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block005.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block006.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block007.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block008.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block009.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block010.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block011.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block012.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block013.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block014.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block015.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block016.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block017.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block018.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block019.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block020.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block021.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block022.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block023.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block024.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block025.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block026.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block027.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block028.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block029.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block030.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block031.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block032.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block033.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block034.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block035.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block036.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block037.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block038.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block039.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block040.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block041.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block042.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block043.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block044.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block045.checked
    · exact FrontChecks.Classification.B15TenFrontChecks.Block046.checked
  have hall := DiskCovering.Exact.Certificate.FiniteRangeCheck.all_of_blocks FrontChecks.Classification.B15TenFrontChecks.gate 64 47
    (by decide) (by decide) hblocks
  intro i
  simpa only [FrontChecks.Classification.B15TenFrontChecks.gate, Bool.and_eq_true] using hall i

end DiskCovering.N27.Lower.B15.K10.Classification.B15TenLayerData
end

section
namespace DiskCovering.N27.Lower.B15.K10.Classification.B15TenLayerData
open DiskCovering.N27.Lower.Residual

/-- All original states are retained. The shared checker theorem derives
pointwise validity from the complete contiguous range of checked blocks. -/
theorem sources_checked : ∀ i, (table.source i).check table.paths=true := by
  have hblocks : ∀ b : Fin 4,
      DiskCovering.Exact.Certificate.FiniteRangeCheck.check SourceChecks.Classification.B15TenSourceChecks.gate (b.val*4096) 4096 = true := by
    intro b
    fin_cases b
    · exact SourceChecks.Classification.B15TenSourceChecks.Block000.checked
    · exact SourceChecks.Classification.B15TenSourceChecks.Block001.checked
    · exact SourceChecks.Classification.B15TenSourceChecks.Block002.checked
    · exact SourceChecks.Classification.B15TenSourceChecks.Block003.checked
  have hall := DiskCovering.Exact.Certificate.FiniteRangeCheck.all_of_blocks SourceChecks.Classification.B15TenSourceChecks.gate 4096 4
    (by decide) (by decide) hblocks
  intro i
  simpa only [SourceChecks.Classification.B15TenSourceChecks.gate, Bool.and_eq_true] using hall i

end DiskCovering.N27.Lower.B15.K10.Classification.B15TenLayerData
end

section
/-! Actual B15/k10/d2 diagrams enter the finite full graph census.
Every side condition below is either derived from the original competitor
or a literal finite gate; no topology or source-cover hypothesis is added.
-/
namespace DiskCovering.N27.Lower.B15.K10.Classification
open DiskCovering.N27.Lower.Classification (ActualCompetitor ActualTwoDeepDiagram)
open DiskCovering.N27.Lower.Residual DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.N27.Lower.B15.K10.Classification.B15TenFinite DiskCovering.N27.Lower.B15.K10.Classification.B15TenLayerData DiskCovering.Exact.Certificate.TwoDeepGraph
open DiskCovering.N27.Lower.Classification.BoundarySourceRealization (FaceRealized FacesRealized face_of_actual face_of_pair)
noncomputable section
set_option maxHeartbeats 0

namespace B15TenFinite
theorem shellOnly_adj_le (d : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 10)
    (s : Fin 10 → Fin 10 → Bool) (hs : ∀ a b,s a b=true → d.shell a b=true)
    (a b : Fin 12) (h : (shellOnly s).adj a b=true) : d.adj a b=true := by
  classical
  revert b h
  refine Fin.addCases (m := 10) (n := 2) (fun a b => ?_) (fun i b => ?_) a
  · refine Fin.addCases (m := 10) (n := 2) (fun b h => ?_) (fun j h => ?_) b
    · simp only [DiskCovering.Exact.Certificate.TwoDeepGraph.Data.adj,shellOnly,Fin.addCases_left] at h ⊢
      exact hs a b h
    · simp only [DiskCovering.Exact.Certificate.TwoDeepGraph.Data.adj,shellOnly,Fin.addCases_left,
        Fin.addCases_right,ite_self] at h
      cases h
  · refine Fin.addCases (m := 10) (n := 2) (fun b h => ?_) (fun j h => ?_) b
    · simp only [DiskCovering.Exact.Certificate.TwoDeepGraph.Data.adj,shellOnly,Fin.addCases_left,
        Fin.addCases_right,ite_self] at h
      cases h
    · simp only [DiskCovering.Exact.Certificate.TwoDeepGraph.Data.adj,shellOnly,Fin.addCases_right,
        Bool.and_false] at h
      cases h

theorem rimOnly_adj_le (d : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 10) (hd : IncidenceValid d)
    (a b : Fin 12) (h : rimOnly.adj a b=true) : d.adj a b=true :=
  shellOnly_adj_le d rim hd.2.2.1 a b h

theorem singleChord_adj_le (d : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 10) (hd : IncidenceValid d)
    (x y : Fin 10) (hxy : d.shell x y=true)
    (a b : Fin 12) (h : (singleChord x y).adj a b=true) : d.adj a b=true := by
  classical
  apply shellOnly_adj_le d _ ?_ a b h
  intro c v hv
  rcases Bool.or_eq_true_iff.mp hv with hr|hp
  · exact hd.2.2.1 c v hr
  · rcases of_decide_eq_true hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hxy
    · rw [hd.2.1]
      exact hxy
end B15TenFinite

structure FifteenTenTwoDeepDiagram {R : ℝ} (C : ActualCompetitor R) where
  word : Fin 2967
  relabel : Elimination.Residual.B15TenRelabel.Data
  core : ActualTwoDeepDiagram C (Elimination.Residual.B15TenTargets.support word)
  frame_binding : core.boundary.relabel=Elimination.Residual.B15TenRelabel.toBoundary relabel
  outside_count : C.outsideBlock.card=0
  ear : Elimination.Residual.B15TenAnnulus.EarChoice
  active_set : Residual.ActiveDiagram.activeSet core.boundary=Elimination.Residual.B15TenAnnulus.present ear
  ear_realized : Elimination.Residual.B15TenAnnulus.EarRealized core ear

namespace FifteenTenTwoDeepDiagram
variable {R : ℝ} {C : ActualCompetitor R} (D : FifteenTenTwoDeepDiagram C)

abbrev vertex := Elimination.Residual.B15TenNetwork.vertex D.core

theorem annulus_realized : FacesRealized C D.vertex (Elimination.Residual.B15TenAnnulus.annulus D.word D.ear) :=
  Elimination.Residual.B15TenAnnulus.annulus_realized D.core D.ear D.active_set (all_front D.word).1
    D.outside_count D.ear_realized

theorem owner_shell_iff (a : Fin 15) (j : Fin 10) :
    VoronoiAdjacent C.centers (D.core.boundary.owner a) (D.core.boundary.shell j) ↔
      a∈Elimination.Residual.B15TenAnnulus.near D.word D.ear j :=
  Elimination.Residual.B15TenAnnulus.owner_shell_iff D.core D.ear D.active_set (all_front D.word).1
    D.outside_count a j

theorem graph_shell_degrees (j : Fin 10) :
    4≤(Elimination.Residual.B15TenAnnulus.near D.word D.ear j).card+shellDegree D.core.graph j := by
  classical
  have h := D.core.graph_shell_degrees D.outside_count j
  rwa [Elimination.Residual.B15TenAnnulus.ownerNeighbors_eq D.core D.ear D.active_set (all_front D.word).1
    D.outside_count j] at h

theorem annulus_adjacency {a b : Fin 27} (hab : annulusAdj D.word D.ear a b=true) :
    Residual.SourceIncidence.Related C (D.vertex a) (D.vertex b) := by
  classical
  obtain ⟨_,F,hF,ha,hb⟩ := of_decide_eq_true hab
  exact D.annulus_realized F hF a b ha hb

theorem adjacency_realized (d : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 10)
    (hd : ∀ a b,d.adj a b=true → VoronoiAdjacent C.centers (D.core.site a) (D.core.site b))
    (a b : Fin 27) (hab : adjacency D.word D.ear d a b=true) :
    Residual.SourceIncidence.Related C (D.vertex a) (D.vertex b) := by
  classical
  unfold adjacency at hab
  split_ifs at hab with ha hb
  · have ea : a=Elimination.Residual.B15TenNetwork.innerLabel ⟨a.val-15,by have := a.isLt;omega⟩ := by
      apply Fin.ext;dsimp [Elimination.Residual.B15TenNetwork.innerLabel];omega
    have eb : b=Elimination.Residual.B15TenNetwork.innerLabel ⟨b.val-15,by have := b.isLt;omega⟩ := by
      apply Fin.ext;dsimp [Elimination.Residual.B15TenNetwork.innerLabel];omega
    change Residual.SourceIncidence.Related C (Elimination.Residual.B15TenNetwork.vertex D.core a) (Elimination.Residual.B15TenNetwork.vertex D.core b)
    rw [ea,eb,Elimination.Residual.B15TenNetwork.vertex_inner,Elimination.Residual.B15TenNetwork.vertex_inner]
    exact Or.inr (hd _ _ hab)
  · exact D.annulus_adjacency hab
  · exact D.annulus_adjacency hab

/-- The base ordinary (`B15Ordinary`), general two-deep ordinary, and path
sources all consume this same physical center map. Positive-scope arms are
never strengthened. -/
theorem source_excluded (i : Fin 14767) (d : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 10)
    (hd : ∀ a b,d.adj a b=true → VoronoiAdjacent C.centers (D.core.site a) (D.core.site b))
    (hs : (table.source i).supported D.word D.ear d=true) : False := by
  classical
  let s := table.source i
  have ho : ∀ j : Fin 15,D.vertex (DiskCovering.N27.Lower.Classification.BoundarySourceRealization.ownerLabel j)=
      Residual.CompetitorGeometry.owner C D.core.boundary.count (Elimination.Residual.B15TenRelabel.ownerEquiv D.relabel j) := by
    intro j
    have he : DiskCovering.N27.Lower.Classification.BoundarySourceRealization.ownerLabel j=Elimination.Residual.B15TenNetwork.ownerLabel j := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt (by have := j.isLt;omega)
    rw [he]
    change Elimination.Residual.B15TenNetwork.vertex D.core (Elimination.Residual.B15TenNetwork.ownerLabel j) = _
    rw [Elimination.Residual.B15TenNetwork.vertex_owner,D.core.boundary.owner_binding,D.frame_binding]
    rfl
  have hf : FacesRealized C D.vertex s.faces := by
    intro F hF
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hF
    apply face_of_pair C D.vertex q.1 q.2
    have hh := List.all_eq_true.mp hs q (List.mem_toFinset.mp hq)
    rcases Bool.or_eq_true_iff.mp hh with he|ha
    · exact Or.inl (congrArg D.vertex (of_decide_eq_true he))
    · exact D.adjacency_realized d hd q.1 q.2 ha
  let f := Elimination.Residual.B15TenRelabel.frame (Elimination.Residual.B15TenRelabel.compose D.relabel s.relative)
  let actual := DiskCovering.N27.Lower.Classification.BoundarySourceRealization.facesRealization C D.core.boundary.count
    (Elimination.Residual.B15TenRelabel.ownerEquiv D.relabel) f s.faces D.vertex ho hf
  have I := actual.incidence (s.mapping table.paths) (s.data table.paths)
    (s.mapping_checked table.paths (sources_checked i) D.relabel)
  cases hk : s.kind with
  | legacy j =>
      exact Elimination.Residual.OrdinaryActual.excluded C D.core.boundary.count j f (Elimination.Residual.B15TenRelabel.frame_valid _)
        (by simpa only [B15TenFinite.Source.data,hk] using I)
  | ordinary j =>
      exact Residual.GeneralOrdinaryActual.excluded C D.core.boundary.count
        (Elimination.AdditionalOrdinary.TwoDeep.Residual.B15TwoDeep.entries j) (Elimination.AdditionalOrdinary.TwoDeep.Residual.B15TwoDeep.actual_check j)
        f (Elimination.Residual.B15TenRelabel.frame_valid _)
        (by simpa only [B15TenFinite.Source.data,hk,Elimination.AdditionalOrdinary.TwoDeep.Residual.B15TwoDeep.data_binding j] using I)
  | path j =>
      exact (table.paths j).excluded (paths_checked j) C D.core.boundary.count
        f (Elimination.Residual.B15TenRelabel.frame_valid _) (by simpa only [B15TenFinite.Source.data,hk] using I)

theorem owner_span_invariant (a b : Fin 15) :
    DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan (Elimination.Residual.B15TenRelabel.owner D.relabel a) (Elimination.Residual.B15TenRelabel.owner D.relabel b)=
      DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan a b := by
  classical
  have h := DiskCovering.N27.Lower.B15.K10.Classification.B15TenSpanCheck.owner_span_table
  exact h D.relabel.ownerReverse D.relabel.ownerBase a b

theorem chord_allowed (a b : Fin 10) (hlt : a<b) (hr : rim a b=false)
    (hab : D.core.graph.shell a b=true) : AllowedChord D.word D.ear a b := by
  classical
  have hadj : VoronoiAdjacent C.centers (D.core.boundary.shell a) (D.core.boundary.shell b) :=
    of_decide_eq_true hab
  have hn : ¬(finRotate 10 a=b ∨ finRotate 10 b=a) := of_decide_eq_false hr
  refine ⟨hlt,hr,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro i hi0 hi1
    exact D.core.boundary.chord_no_common_owner hn hadj i
      ((D.owner_shell_iff i a).mpr hi0) ((D.owner_shell_iff i b).mpr hi1)
  · intro i hi j hj
    let p : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.centers).Walk
        (D.core.boundary.owner i) (D.core.boundary.owner j) :=
      .cons ((D.owner_shell_iff i a).mpr hi) (.cons hadj
        (.cons (voronoiDualGraph_symmetric C.centers ((D.owner_shell_iff j b).mpr hj)) .nil))
    have h := D.core.boundary.owner_path_span_three (by decide : 15≤16) p (Nat.le_refl 3)
    rw [D.frame_binding] at h
    change DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan (Elimination.Residual.B15TenRelabel.owner D.relabel i)
      (Elimination.Residual.B15TenRelabel.owner D.relabel j)≤5 at h
    rwa [D.owner_span_invariant] at h

variable (s : Fin 1832) (hw : table.word s=D.word) (he : table.ear s=D.ear)

include hw he in
theorem blocked_absent (a b : Fin 10) (j : Fin 14767)
    (hm : ((a,b),j)∈table.blocked s) : D.core.graph.shell a b=false := by
  classical
  cases hab : D.core.graph.shell a b with
  | false => rfl
  | true =>
      exfalso
      have hs := (table.format_sound format_checked).2 s ((a,b),j) hm
      rw [hw,he] at hs
      apply D.source_excluded j (singleChord a b) ?_ hs
      intro x y hxy
      exact (D.core.graph_adj_iff x y).mp
        (singleChord_adj_le D.core.graph D.core.graph_incidence a b hab x y hxy)

def flagWord (i : Fin 13) : Bool :=
  decide (i.val<(table.chordCount s).val) &&
    D.core.graph.shell (table.chord s i).1 (table.chord s i).2
def flags : Fin 8192 := encodeMask14 (by decide : 13≤14) (D.flagWord s)

theorem selected_iff (i : Fin 13) : table.selected s (D.flags s) i=true ↔
    i.val<(table.chordCount s).val ∧
      D.core.graph.shell (table.chord s i).1 (table.chord s i).2=true := by
  classical
  have hm : mask (D.flags s)=D.flagWord s := mask_encode14 (by decide) (D.flagWord s)
  simp [B15TenFinite.Table.selected,hm,flagWord,Bool.and_eq_true]

include hw he in
theorem actual_chord_listed (a b : Fin 10) (hlt : a<b) (hr : rim a b=false)
    (hab : D.core.graph.shell a b=true) :
    ∃ i : Fin 13,i.val<(table.chordCount s).val ∧ table.chord s i=(a,b) := by
  classical
  have hc := D.chord_allowed a b hlt hr hab
  rw [← hw,← he] at hc
  rcases (table.format_sound format_checked).1 s a b hc with hl|hb
  · exact hl
  · obtain ⟨j,hj⟩ := hb
    have hh := D.blocked_absent s hw he a b j hj
    rw [hh] at hab
    contradiction

include hw he in
theorem shell_eq : D.core.graph.shell=table.shell s (D.flags s) := by
  classical
  funext a b
  apply Bool.eq_iff_iff.mpr
  have hi := D.core.graph_incidence
  constructor
  · intro hab
    by_cases hr : rim a b=true
    · simp only [B15TenFinite.Table.shell,hr,Bool.true_or]
    · have hrf : rim a b=false := by cases hx : rim a b <;> simp_all
      have hne : a≠b := by intro h;subst b;rw [hi.1] at hab;contradiction
      rcases lt_or_gt_of_ne hne with hlt|hlt
      · obtain ⟨i,hbound,hends⟩ := D.actual_chord_listed s hw he a b hlt hrf hab
        apply Bool.or_eq_true_iff.mpr
        right
        apply decide_eq_true
        refine ⟨i,(D.selected_iff s i).mpr ⟨hbound,?_⟩,Or.inl hends⟩
        simpa only [hends] using hab
      · have hr' : rim b a=false := by simpa only [rim,or_comm] using hrf
        have hb' : D.core.graph.shell b a=true := (hi.2.1 a b).symm.trans hab
        obtain ⟨i,hbound,hends⟩ := D.actual_chord_listed s hw he b a hlt hr' hb'
        apply Bool.or_eq_true_iff.mpr
        right
        apply decide_eq_true
        refine ⟨i,(D.selected_iff s i).mpr ⟨hbound,?_⟩,Or.inr hends⟩
        simpa only [hends] using hb'
  · intro h
    rcases Bool.or_eq_true_iff.mp h with hr|hc
    · exact hi.2.2.1 a b hr
    · obtain ⟨i,hsel,hends⟩ := of_decide_eq_true hc
      have hh := (D.selected_iff s i).mp hsel |>.2
      rcases hends with hends|hends
      · simpa only [hends] using hh
      · rw [hi.2.1 a b]
        simpa only [hends] using hh

include hw he in
theorem skeleton_good : table.skeletonGood s (D.flags s) := by
  classical
  have hs := D.core.graph_structural
  constructor
  · intro i j hi hj hcross
    have hi' := (D.selected_iff s i).mp hi |>.2
    have hj' := (D.selected_iff s j).mp hj |>.2
    have hf := hs.2.1 _ _ _ _ hcross hi'
    rw [hf] at hj'
    contradiction
  · intro a b hab
    rw [← D.shell_eq s hw he] at hab ⊢
    have hcount := hs.1.2.2.2.1 a b hab
    unfold shellCount at hcount
    omega

include hw he in
theorem core_good : table.coreGood s (D.flags s) D.core.graph := by
  classical
  have hs := D.core.graph_structural
  refine ⟨hs.1,?_,hs.2.2.2.2.1,hs.2.2.2.2.2,?_⟩
  · intro i hi
    have hi' := (D.selected_iff s i).mp hi |>.2
    exact ⟨noSplitAt_of_unsplit hs.2.2.1 _ _ hi',noSplitAt_of_unsplit hs.2.2.2.1 _ _ hi'⟩
  · intro j
    rw [hw,he]
    exact D.graph_shell_degrees j

end FifteenTenTwoDeepDiagram
end
end DiskCovering.N27.Lower.B15.K10.Classification
end

section
/-! Entire actual parent (15,10,2,0), including every owner-ear choice,
all actual shell chords, and both global orders of the same two deep
physical centers.  No finite source-cover or annulus hypothesis remains.
-/
namespace DiskCovering.N27.Lower.B15.K10.Classification
open DiskCovering.N27.Lower.Classification (ActualBoundaryDiagram ActualCompetitor ActualTwoDeepDiagram)
open DiskCovering.N27.Lower.Residual DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Exact.Certificate.TwoDeepGraph DiskCovering.N27.Lower.B15.K10.Classification.B15TenFinite DiskCovering.N27.Lower.B15.K10.Classification.B15TenLayerData
open scoped Classical
noncomputable section
set_option maxHeartbeats 0

namespace FifteenTenTwoDeepDiagram
variable {R : ℝ} {C : ActualCompetitor R}

theorem excluded (D : FifteenTenTwoDeepDiagram C) : False := by
  have hfront := (of_decide_eq_true (all_front D.word).2) D.ear
    (Elimination.Residual.B15TenAnnulus.good_support D.core D.ear D.active_set)
  rcases hfront with hfront|hstate
  · obtain ⟨i,_hi,hsource⟩ := List.any_eq_true.mp hfront
    apply D.source_excluded i rimOnly ?_ hsource
    intro a b hab
    exact (D.core.graph_adj_iff a b).mp
      (rimOnly_adj_le D.core.graph D.core.graph_incidence a b hab)
  · obtain ⟨s,_hslot,hw,he⟩ := hstate
    have h := DiskCovering.N27.Lower.B15.K10.Classification.B15TenSharedCoverage.complete table all_core s (D.flags s) D.core.graph
      (D.shell_eq s hw he) (D.skeleton_good s hw he) D.core.graph_structural
    obtain ⟨i,_hi,hsource⟩ := List.any_eq_true.mp h
    rw [hw,he] at hsource
    exact D.source_excluded i D.core.graph
      (fun a b hab => (D.core.graph_adj_iff a b).mp hab) hsource

end FifteenTenTwoDeepDiagram

namespace ActualCompetitor
open DiskCovering.N27.Lower.Classification.ActualCompetitor (blockDeep interfaceShell outsideBlock owners)
variable {R : ℝ} (C : ActualCompetitor R)

theorem fifteen_ten_twoDeep_excluded (hB : C.owners.card=15)
    (hk : C.interfaceShell.card=10) (hd : C.blockDeep.card=2)
    (ha : C.outsideBlock.card=0) : False := by
  obtain ⟨w,r,hr⟩ := Elimination.Residual.B15TenSupportClassification.actual_survivor C hB hk ha
  let boundary : ActualBoundaryDiagram C (Elimination.Residual.B15TenTargets.support w) :=
    ⟨hB,hk,Elimination.Residual.B15TenRelabel.toBoundary r,hr⟩
  let core : ActualTwoDeepDiagram C (Elimination.Residual.B15TenTargets.support w) := ⟨boundary,hd,false⟩
  obtain ⟨e,he,hreal⟩ := Elimination.Residual.B15TenAnnulus.actual_choice core r rfl
  let D : FifteenTenTwoDeepDiagram C := ⟨w,r,core,rfl,ha,e,he,hreal⟩
  exact D.excluded

end ActualCompetitor
end
end DiskCovering.N27.Lower.B15.K10.Classification
end

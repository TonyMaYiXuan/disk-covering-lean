module

public import DiskCovering.N27.Lower.B15.Classification.B15TenLayerData
public import DiskCovering.N27.Lower.B15.Classification.B15TenSpanCheck
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks
public import DiskCovering.N27.Lower.B15.Classification.B15TenSourceChecks
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportClassification
public import DiskCovering.N27.Lower.Classification.BoundaryChordFaces

@[expose] public section

/-! Actual B15/k10/d2 diagrams enter the finite full graph census.
Every side condition below is either derived from the original competitor
or a literal finite gate; no topology or source-cover hypothesis is added.
-/
namespace DiskCovering.N27.Classification
open Residual UnitDiskVoronoi ActualFaceGeometry CentralBarrier
open B15TenFinite B15TenLayerData Exact.TwoDeepGraph
open BoundarySourceRealization (FaceRealized FacesRealized face_of_actual face_of_pair)
noncomputable section
set_option maxHeartbeats 0

namespace B15TenFinite
theorem shellOnly_adj_le (d : Exact.TwoDeepGraph.Data 10)
    (s : Fin 10 → Fin 10 → Bool) (hs : ∀ a b,s a b=true → d.shell a b=true)
    (a b : Fin 12) (h : (shellOnly s).adj a b=true) : d.adj a b=true := by
  classical
  revert b h
  refine Fin.addCases (m := 10) (n := 2) (fun a b => ?_) (fun i b => ?_) a
  · refine Fin.addCases (m := 10) (n := 2) (fun b h => ?_) (fun j h => ?_) b
    · simp only [Exact.TwoDeepGraph.Data.adj,shellOnly,Fin.addCases_left] at h ⊢
      exact hs a b h
    · simp only [Exact.TwoDeepGraph.Data.adj,shellOnly,Fin.addCases_left,
        Fin.addCases_right,ite_self] at h
      cases h
  · refine Fin.addCases (m := 10) (n := 2) (fun b h => ?_) (fun j h => ?_) b
    · simp only [Exact.TwoDeepGraph.Data.adj,shellOnly,Fin.addCases_left,
        Fin.addCases_right,ite_self] at h
      cases h
    · simp only [Exact.TwoDeepGraph.Data.adj,shellOnly,Fin.addCases_right,
        Bool.and_false] at h
      cases h

theorem rimOnly_adj_le (d : Exact.TwoDeepGraph.Data 10) (hd : IncidenceValid d)
    (a b : Fin 12) (h : rimOnly.adj a b=true) : d.adj a b=true :=
  shellOnly_adj_le d rim hd.2.2.1 a b h

theorem singleChord_adj_le (d : Exact.TwoDeepGraph.Data 10) (hd : IncidenceValid d)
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
  relabel : B15TenRelabel.Data
  core : ActualTwoDeepDiagram C (B15TenTargets.support word)
  frame_binding : core.boundary.relabel=B15TenRelabel.toBoundary relabel
  outside_count : C.outsideBlock.card=0
  ear : B15TenAnnulus.EarChoice
  active_set : ActiveDiagram.activeSet core.boundary=B15TenAnnulus.present ear
  ear_realized : B15TenAnnulus.EarRealized core ear

namespace FifteenTenTwoDeepDiagram
variable {R : ℝ} {C : ActualCompetitor R} (D : FifteenTenTwoDeepDiagram C)

abbrev vertex := B15TenNetwork.vertex D.core

theorem annulus_realized : FacesRealized C D.vertex (B15TenAnnulus.annulus D.word D.ear) :=
  B15TenAnnulus.annulus_realized D.core D.ear D.active_set (all_front D.word).1
    D.outside_count D.ear_realized

theorem owner_shell_iff (a : Fin 15) (j : Fin 10) :
    VoronoiAdjacent C.centers (D.core.boundary.owner a) (D.core.boundary.shell j) ↔
      a∈B15TenAnnulus.near D.word D.ear j :=
  B15TenAnnulus.owner_shell_iff D.core D.ear D.active_set (all_front D.word).1
    D.outside_count a j

theorem graph_shell_degrees (j : Fin 10) :
    4≤(B15TenAnnulus.near D.word D.ear j).card+shellDegree D.core.graph j := by
  classical
  have h := D.core.graph_shell_degrees D.outside_count j
  rwa [B15TenAnnulus.ownerNeighbors_eq D.core D.ear D.active_set (all_front D.word).1
    D.outside_count j] at h

theorem annulus_adjacency {a b : Fin 27} (hab : annulusAdj D.word D.ear a b=true) :
    SourceIncidence.Related C (D.vertex a) (D.vertex b) := by
  classical
  obtain ⟨_,F,hF,ha,hb⟩ := of_decide_eq_true hab
  exact D.annulus_realized F hF a b ha hb

theorem adjacency_realized (d : Exact.TwoDeepGraph.Data 10)
    (hd : ∀ a b,d.adj a b=true → VoronoiAdjacent C.centers (D.core.site a) (D.core.site b))
    (a b : Fin 27) (hab : adjacency D.word D.ear d a b=true) :
    SourceIncidence.Related C (D.vertex a) (D.vertex b) := by
  classical
  unfold adjacency at hab
  split_ifs at hab with ha hb
  · have ea : a=B15TenNetwork.innerLabel ⟨a.val-15,by have := a.isLt;omega⟩ := by
      apply Fin.ext;dsimp [B15TenNetwork.innerLabel];omega
    have eb : b=B15TenNetwork.innerLabel ⟨b.val-15,by have := b.isLt;omega⟩ := by
      apply Fin.ext;dsimp [B15TenNetwork.innerLabel];omega
    change SourceIncidence.Related C (B15TenNetwork.vertex D.core a) (B15TenNetwork.vertex D.core b)
    rw [ea,eb,B15TenNetwork.vertex_inner,B15TenNetwork.vertex_inner]
    exact Or.inr (hd _ _ hab)
  · exact D.annulus_adjacency hab
  · exact D.annulus_adjacency hab

/-- The legacy, full-domain ordinary, and path sources all consume this
same physical center map. Positive-scope arms are never strengthened. -/
theorem source_excluded (i : Fin 14767) (d : Exact.TwoDeepGraph.Data 10)
    (hd : ∀ a b,d.adj a b=true → VoronoiAdjacent C.centers (D.core.site a) (D.core.site b))
    (hs : (table.source i).supported D.word D.ear d=true) : False := by
  classical
  let s := table.source i
  have ho : ∀ j : Fin 15,D.vertex (BoundarySourceRealization.ownerLabel j)=
      CompetitorGeometry.owner C D.core.boundary.count (B15TenRelabel.ownerEquiv D.relabel j) := by
    intro j
    have he : BoundarySourceRealization.ownerLabel j=B15TenNetwork.ownerLabel j := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt (by have := j.isLt;omega)
    rw [he]
    change B15TenNetwork.vertex D.core (B15TenNetwork.ownerLabel j) = _
    rw [B15TenNetwork.vertex_owner,D.core.boundary.owner_binding,D.frame_binding]
    rfl
  have hf : FacesRealized C D.vertex s.faces := by
    intro F hF
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hF
    apply face_of_pair C D.vertex q.1 q.2
    have hh := List.all_eq_true.mp hs q (List.mem_toFinset.mp hq)
    rcases Bool.or_eq_true_iff.mp hh with he|ha
    · exact Or.inl (congrArg D.vertex (of_decide_eq_true he))
    · exact D.adjacency_realized d hd q.1 q.2 ha
  let f := B15TenRelabel.frame (B15TenRelabel.compose D.relabel s.relative)
  let actual := BoundarySourceRealization.facesRealization C D.core.boundary.count
    (B15TenRelabel.ownerEquiv D.relabel) f s.faces D.vertex ho hf
  have I := actual.incidence (s.mapping table.paths) (s.data table.paths)
    (s.mapping_checked table.paths (sources_checked i) D.relabel)
  cases hk : s.kind with
  | legacy j =>
      exact OrdinaryActual.excluded C D.core.boundary.count j f (B15TenRelabel.frame_valid _)
        (by simpa only [Source.data,hk] using I)
  | ordinary j =>
      exact GeneralOrdinaryActual.excluded C D.core.boundary.count
        (AdditionalOrdinary.B15TwoDeep.entries j) (AdditionalOrdinary.B15TwoDeep.actual_check j)
        f (B15TenRelabel.frame_valid _)
        (by simpa only [Source.data,hk,AdditionalOrdinary.B15TwoDeep.data_binding j] using I)
  | path j =>
      exact (table.paths j).excluded (paths_checked j) C D.core.boundary.count
        f (B15TenRelabel.frame_valid _) (by simpa only [Source.data,hk] using I)

theorem owner_span_invariant (a b : Fin 15) :
    ShortPaths.cyclicSpan (B15TenRelabel.owner D.relabel a) (B15TenRelabel.owner D.relabel b)=
      ShortPaths.cyclicSpan a b := by
  classical
  have h := B15TenSpanCheck.owner_span_table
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
    let p : (VoronoiInteriorLink.siteGraph C.centers).Walk
        (D.core.boundary.owner i) (D.core.boundary.owner j) :=
      .cons ((D.owner_shell_iff i a).mpr hi) (.cons hadj
        (.cons (voronoiDualGraph_symmetric C.centers ((D.owner_shell_iff j b).mpr hj)) .nil))
    have h := D.core.boundary.owner_path_span_three (by decide : 15≤16) p (Nat.le_refl 3)
    rw [D.frame_binding] at h
    change ShortPaths.cyclicSpan (B15TenRelabel.owner D.relabel i)
      (B15TenRelabel.owner D.relabel j)≤5 at h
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
  simp [Table.selected,hm,flagWord,Bool.and_eq_true]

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
    · simp only [Table.shell,hr,Bool.true_or]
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
end DiskCovering.N27.Classification

module

public import DiskCovering.N27.Lower.B15.ActualFaces
public import DiskCovering.N27.Lower.B15.FaceTemplates
public import DiskCovering.N27.Lower.B15.K10.OrderedSupportData
public import DiskCovering.N27.Lower.B15.K11.SupportData
public import DiskCovering.N27.Lower.Classification.Bundle07

@[expose] public section

section
/-! Every face of the complete actual competitor belongs to the finite
template family.  This is the geometric completeness bridge: actual
chord exclusions and actual shell-edge face incidence are used before
the finite three-label classification. -/
namespace DiskCovering.N27.Lower.B15.Classification
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.N27.Lower.Residual DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.N27.Lower.B15.Classification.B15LayerData DiskCovering.N27.Lower.B15.Classification.B15SourceRealization
open scoped Classical
noncomputable section
set_option maxHeartbeats 0

namespace ColoredNineShellDiagram
variable {R : ℝ} {C : ActualCompetitor R} (E : ColoredNineShellDiagram C)

theorem actual_edge_permitted {a b : Fin 27}
    (hab : VoronoiAdjacent C.centers (E.vertex a) (E.vertex b)) :
    DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.edge a b=true := by
  rcases label_cases a with ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩ <;>
    rcases label_cases b with ⟨b,rfl⟩ | ⟨b,rfl⟩ | ⟨b,rfl⟩ <;>
    simp only [E.vertex_owner,E.vertex_shell,E.vertex_deep] at hab
  · exact (DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.edge_owner_owner a b).mpr (E.no_owner_chord hab)
  · exact DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.edge_owner_shell a b
  · exact False.elim (E.no_owner_deep a b hab)
  · rw [DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.edge_comm]
    exact DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.edge_owner_shell b a
  · exact (DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.edge_shell_shell a b).mpr (E.base.no_shell_chord hab)
  · exact DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.edge_shell_deep a b
  · exact False.elim (E.no_owner_deep b a (voronoiDualGraph_symmetric C.centers hab))
  · rw [DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.edge_comm]
    exact DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.edge_shell_deep b a
  · exact DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.edge_deep_deep a b
      (fun he => hab.1 (congrArg E.deep he))

theorem outer_normalized (j : Fin 9) :
    E.normalizedFace (E.base.outerFace j)=DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.outer E.state j := by
  apply E.normalizedFace_triangle
  change (E.base.outerFace j).val =
    {E.vertex (shellLabel j),E.vertex (shellLabel (next j)),
      E.vertex (ownerLabel (Elimination.Residual.B15SupportTargets.support (stateWord E.state) j))}
  rw [E.vertex_shell,E.vertex_shell,E.vertex_owner,E.word_binding]
  exact E.base.outer_labels j

theorem inner_normalized (j : Fin 9) :
    E.normalizedFace (E.base.innerFace j)=DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.inner E.state j := by
  apply E.normalizedFace_triangle
  change (E.base.innerFace j).val =
    {E.vertex (shellLabel j),E.vertex (shellLabel (next j)),E.vertex (deepLabel (colors E.state j))}
  rw [E.vertex_shell,E.vertex_shell,E.vertex_deep]
  exact E.inner_labels j

theorem known_subset_actualFaces : DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.known E.state⊆E.actualFaces := by
  intro f hf
  rcases Finset.mem_union.mp hf with ho | hi
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ho
    exact Finset.mem_image.mpr ⟨E.base.outerFace j,Finset.mem_univ _,E.outer_normalized j⟩
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_image.mpr ⟨E.base.innerFace j,Finset.mem_univ _,E.inner_normalized j⟩

theorem actual_shell_pairs {f : Finset (Fin 27)} (hf : f∈E.actualFaces) :
    DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.ShellPairs E.state f := by
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hf
  intro j ha hb
  have ha' : E.base.shell j∈g.val := by
    simpa only [E.vertex_shell] using (E.mem_normalizedFace g (shellLabel j)).mp ha
  have hb' : E.base.shell (next j)∈g.val := by
    simpa only [E.vertex_shell] using (E.mem_normalizedFace g (shellLabel (next j))).mp hb
  rcases E.shell_edge_faces j g ha' hb' with rfl | rfl
  · exact Or.inl (E.outer_normalized j)
  · exact Or.inr (E.inner_normalized j)

theorem actualFaces_subset_templates : E.actualFaces⊆DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.templates E.state := by
  intro f hf
  obtain ⟨a,b,c,hab,hac,hbc,hfval⟩ := Finset.card_eq_three.mp (E.actualFaces_card_three hf)
  subst f
  apply DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.classify_triangle
  · exact E.actual_edge_permitted (E.actualFaces_pair hf (by simp) (by simp) hab)
  · exact E.actual_edge_permitted (E.actualFaces_pair hf (by simp) (by simp) hbc)
  · exact E.actual_edge_permitted (E.actualFaces_pair hf (by simp) (by simp) hac.symm)
  · exact E.actual_shell_pairs hf

/-- Filtering the complete actual family may be done inside the proved
finite family, provided actual membership is retained. -/
theorem actual_filter (P : Finset (Fin 27) → Prop) [DecidablePred P] :
    E.actualFaces.filter P=
      ((DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.templates E.state).filter P).filter (fun f => f∈E.actualFaces) := by
  ext f
  simp only [Finset.mem_filter]
  constructor
  · exact fun h => ⟨⟨E.actualFaces_subset_templates h.1,h.2⟩,h.1⟩
  · exact fun h => ⟨h.2,h.1.2⟩

theorem actualFaces_pos_incidence_adj (a b : Fin 27) (hne : a≠b)
    (h : 0 < incidence E.actualFaces a b) :
    VoronoiAdjacent C.centers (E.vertex a) (E.vertex b) := by
  obtain ⟨f,hf⟩ := Finset.card_pos.mp h
  have hm := Finset.mem_filter.mp hf
  exact E.actualFaces_pair hm.1 hm.2.1 hm.2.2 hne

end ColoredNineShellDiagram
end
end DiskCovering.N27.Lower.B15.Classification
end

section
/-! Complete normalized word transport for the two fifteen-owner
high-shell parents.  The a=1 entry consumes the proved original-label
attachment collar order; the finite catalogue has no order hypothesis. -/
namespace DiskCovering.N27.Lower.B15.Classification.B15HighOrderedClassification
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval DiskCovering.N27.Lower.Exact.BoundaryDihedral DiskCovering.N27.Lower.Classification.OrderedSupportWords DiskCovering.N27.Lower.Classification.SupportAccounting
open DiskCovering.N27.Lower.Residual Residual.MixedSupportOrder
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

theorem actual_relabel_of_table {k m : ℕ} (hk0 : 0<k) (hk11 : k≤11)
    (hB : C.owners.card=15) (hk : C.interfaceShell.card=k)
    (ha : C.outsideBlock.card≤1) (t : DiskCovering.N27.Lower.Classification.OrderedSupportCatalogue.Table)
    (ht : t.check (m:=m) (by decide : 0<15) hk0 3 DiskCovering.N27.Lower.B15.Classification.B15HighSupportDomain.valid=true) :
    ∃ w : Fin (m+1),∃ r : DiskCovering.N27.Lower.Exact.BoundaryDihedral.Data 15 k,
      Relabels r (t.support (by decide) 3 w) (DiskCovering.N27.Lower.Classification.BoundaryLabels.support C hB hk) := by
  let u := DiskCovering.N27.Lower.Classification.BoundaryLabels.support C hB hk
  have horder := DiskCovering.N27.Lower.B15.Classification.B15HighSupportDomain.actual_order C hB hk hk11 ha
  have hused := DiskCovering.N27.Lower.B15.Classification.B15HighSupportDomain.actual_used C hB hk hk11
  obtain ⟨w,hw,htwo,r,hr⟩ := DiskCovering.N27.Lower.Classification.OrderedSupportWords.extract
    (by omega : 15=15 ∨ 15=16) (by omega : k≤17) hk0 u horder hused
    (DiskCovering.N27.Lower.Classification.BoundaryLabels.support_neighbor_span C hB hk)
    (DiskCovering.N27.Lower.Classification.BoundaryLabels.support_two_step_span C hB (by decide : 15≤16) hk)
  have hv : DiskCovering.N27.Lower.B15.Classification.B15HighSupportDomain.valid w=true := by
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true htwo,?_⟩
    rw [relabel_used (by decide : 15≤17) (by omega : k≤17) r hr,
      relabel_repeated (by decide : 15≤17) (by omega : k≤17) r hr]
    exact DiskCovering.N27.Lower.B15.Classification.B15HighSupportDomain.actual_scalar C hB hk
  let answer := t.entry (m:=m) (by decide : 0<15) hk0 3 w
  have had : Relabels answer.2 (t.support (by decide) 3 answer.1)
      (DiskCovering.N27.Lower.Classification.OrderedSupportWords.support (by decide) w) :=
    t.complete (by decide) hk0 3 DiskCovering.N27.Lower.B15.Classification.B15HighSupportDomain.valid ht w hw hv
  exact ⟨answer.1,DiskCovering.N27.Lower.Exact.BoundaryDihedral.compose r answer.2,
    relabels_compose (by decide : 15≤17) (by omega : k≤17) r answer.2 hr had⟩

abbrev supportTen (w : Fin 2967) : Fin 10 → Fin 15 :=
  K10.Classification.B15TenOrderedSupportData.table.support (by decide) 3 w

abbrev supportEleven (w : Fin 12088) : Fin 11 → Fin 15 :=
  K11.Classification.B15ElevenSupportData.table.support (by decide) 3 w

theorem ten_relabel (hB : C.owners.card=15) (hk : C.interfaceShell.card=10)
    (ha : C.outsideBlock.card≤1) :
    ∃ w : Fin 2967,∃ r : DiskCovering.N27.Lower.Exact.BoundaryDihedral.Data 15 10,
      Relabels r (supportTen w) (DiskCovering.N27.Lower.Classification.BoundaryLabels.support C hB hk) :=
  actual_relabel_of_table C (by decide) (by decide) hB hk ha
    K10.Classification.B15TenOrderedSupportData.table K10.Classification.B15TenOrderedSupportData.checked

theorem eleven_relabel (hB : C.owners.card=15) (hk : C.interfaceShell.card=11)
    (ha : C.outsideBlock.card=0) :
    ∃ w : Fin 12088,∃ r : DiskCovering.N27.Lower.Exact.BoundaryDihedral.Data 15 11,
      Relabels r (supportEleven w) (DiskCovering.N27.Lower.Classification.BoundaryLabels.support C hB hk) :=
  actual_relabel_of_table C (by decide) (by decide) hB hk (by omega)
    K11.Classification.B15ElevenSupportData.table K11.Classification.B15ElevenSupportData.checked


end
end DiskCovering.N27.Lower.B15.Classification.B15HighOrderedClassification
end

section
/-! The complete 15-edge outer fan is forced by the actual owner-shell
incidences.  Each shell sees the unique short owner arc determined by
its two actual supports. No annular ordering is assumed. -/
namespace DiskCovering.N27.Lower.B15.Classification
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.N27.Lower.Residual DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.N27.Lower.B15.Classification.B15LayerData DiskCovering.N27.Lower.B15.Classification.B15SourceRealization
open scoped Classical
noncomputable section
set_option maxHeartbeats 0

namespace ColoredNineShellDiagram
variable {R : ℝ} {C : ActualCompetitor R} (E : ColoredNineShellDiagram C)

def fanMembership (j : Fin 9) (i : Fin 15) : Bool :=
  decide (DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.fan i j∈E.actualFaces)

private theorem template_owner (i : Fin 15) : ownerLabel i = DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.owner i := rfl
private theorem template_shell (j : Fin 9) : shellLabel j = DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.shell j := rfl

theorem actual_fan_local (i : Fin 15) (j : Fin 9) :
    E.actualFaces.filter (DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.touch (ownerLabel i) (shellLabel j))=
      DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.fanLocal E.state i j
        (E.fanMembership j (ownerPrev i)) (E.fanMembership j i) := by
  rw [E.actual_filter,template_owner,template_shell,DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.fan_touch]
  have hk {f : Finset (Fin 27)}
      (hf : f∈(DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.known E.state).filter
        (DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.touch (DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.owner i) (DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.shell j))) : f∈E.actualFaces :=
    E.known_subset_actualFaces (Finset.mem_filter.mp hf).1
  ext f
  have hkf := @hk f
  by_cases hp : DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.fan (ownerPrev i) j∈E.actualFaces <;>
    by_cases hn : DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.fan i j∈E.actualFaces <;>
    simp [DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.fanLocal,fanMembership,hp,hn] <;> aesop

theorem fan_incidence (i : Fin 15) (j : Fin 9) :
    incidence E.actualFaces (ownerLabel i) (shellLabel j)=
      DiskCovering.N27.Lower.B15.Classification.B15CentralGrammar.fanCount (stateWord E.state) j (E.fanMembership j) i := by
  change (E.actualFaces.filter (DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.touch (ownerLabel i) (shellLabel j))).card=_
  rw [E.actual_fan_local,DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.fanLocal_card]
  rfl

theorem shell_nonowner (j : Fin 9) : E.base.shell j∉C.owners :=
  DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp
    (C.block_subset_nonowners (Finset.mem_inter.mp (E.base.shell_mem j)).1)

theorem fan_valid (j : Fin 9) :
    DiskCovering.N27.Lower.B15.Classification.B15CentralGrammar.FanValid (stateWord E.state) j (E.fanMembership j) := by
  constructor
  · intro i
    have hne : shellLabel j≠ownerLabel i := by
      intro h
      have hv := congrArg Fin.val h
      change 15+j.val=i.val at hv
      have hi := i.isLt
      omega
    have h := E.incidence_zero_or_two (shellLabel j) (ownerLabel i) hne
      (by simpa only [E.vertex_shell] using E.shell_nonowner j)
    rw [incidence_comm,E.fan_incidence] at h
    exact h
  · intro i hi
    have hf : DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.fan i j∈E.actualFaces := of_decide_eq_true hi
    have hleft : VoronoiAdjacent C.centers
        (E.base.owner (Elimination.Residual.B15SupportTargets.support (stateWord E.state) (prev j)))
        (E.base.shell j) := by
      rw [E.word_binding]
      simpa only [E.base.next_prev] using E.base.support_right_adj (prev j)
    have hright (k : Fin 15) (hk : ownerLabel k∈DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.fan i j) :
        VoronoiAdjacent C.centers (E.base.owner k) (E.base.shell j) := by
      have hne : ownerLabel k≠shellLabel j := by
        intro h
        have hv := congrArg Fin.val h
        change k.val=15+j.val at hv
        have hlt := k.isLt
        omega
      simpa only [E.vertex_owner,E.vertex_shell] using
        E.actualFaces_pair hf hk (by simp [template_shell,DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.fan,DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.tri]) hne
    have hl : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.centers).Adj
        (E.base.owner (Elimination.Residual.B15SupportTargets.support (stateWord E.state) (prev j)))
        (E.base.shell j) := hleft
    have hr (k : Fin 15) (hk : ownerLabel k∈DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.fan i j) :
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.centers).Adj (E.base.shell j) (E.base.owner k) :=
      voronoiDualGraph_symmetric C.centers (hright k hk)
    constructor
    · have hi := hr i (by simp [template_owner,DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.fan,DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.tri])
      exact E.base.owner_path_span_two (.cons hl (.cons hi .nil)) (by simp)
    · have hn := hr (ownerNext i) (by simp [template_owner,DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.fan,DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.tri])
      exact E.base.owner_path_span_two (.cons hl (.cons hn .nil)) (by simp)

theorem fan_exact (j : Fin 9) :
    E.fanMembership j=DiskCovering.N27.Lower.B15.Classification.B15CentralGrammar.shortFan (stateWord E.state) j :=
  DiskCovering.N27.Lower.B15.Classification.B15CentralGrammar.outerFan_complete _ j _ (E.fan_valid j)

theorem fan_actual (i : Fin 15) (j : Fin 9)
    (h : DiskCovering.N27.Lower.B15.Classification.B15CentralGrammar.shortFan (stateWord E.state) j i=true) :
    DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.fan i j∈E.actualFaces := by
  have he := congrFun (E.fan_exact j) i
  exact of_decide_eq_true (he.trans h)

theorem fan_realized :
    FacesRealized C E.vertex (DiskCovering.N27.Lower.B15.Classification.B15SourceFaces.fan (stateWord E.state)) := by
  intro f hf
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hf
  have h := (Finset.mem_filter.mp hij).2
  obtain ⟨g,hg⟩ := E.actualFace_exists (E.fan_actual i j h)
  apply face_of_actual C E.vertex _ g
  intro a ha
  rw [hg]
  apply Finset.mem_image.mpr
  refine ⟨a,?_,rfl⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with ha | ha | ha
  · have he : a=ownerLabel i := Fin.ext ha
    rw [he]; simp [template_owner,DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.fan,DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.tri]
  · have he : a=ownerLabel (ownerNext i) := Fin.ext ha
    rw [he]; simp [template_owner,DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.fan,DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.tri]
  · have he : a=shellLabel j := Fin.ext ha
    rw [he]; simp [template_shell,DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.fan,DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.tri]


end ColoredNineShellDiagram
end
end DiskCovering.N27.Lower.B15.Classification
end

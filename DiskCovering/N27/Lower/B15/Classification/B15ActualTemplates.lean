module

public import DiskCovering.N27.Lower.B15.Classification.B15ActualFaces
public import DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates

@[expose] public section

/-! Every face of the complete actual competitor belongs to the finite
template family.  This is the geometric completeness bridge: actual
chord exclusions and actual shell-edge face incidence are used before
the finite three-label classification. -/
namespace DiskCovering.N27.Classification
open Residual UnitDiskVoronoi ActualFaceGeometry CentralBarrier
open B15LayerData B15SourceRealization
open scoped Classical
noncomputable section
set_option maxHeartbeats 0

namespace ColoredNineShellDiagram
variable {R : ℝ} {C : ActualCompetitor R} (E : ColoredNineShellDiagram C)

theorem actual_edge_permitted {a b : Fin 27}
    (hab : VoronoiAdjacent C.centers (E.vertex a) (E.vertex b)) :
    B15FaceTemplates.edge a b=true := by
  rcases label_cases a with ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩ <;>
    rcases label_cases b with ⟨b,rfl⟩ | ⟨b,rfl⟩ | ⟨b,rfl⟩ <;>
    simp only [E.vertex_owner,E.vertex_shell,E.vertex_deep] at hab
  · exact (B15FaceTemplates.edge_owner_owner a b).mpr (E.no_owner_chord hab)
  · exact B15FaceTemplates.edge_owner_shell a b
  · exact False.elim (E.no_owner_deep a b hab)
  · rw [B15FaceTemplates.edge_comm]
    exact B15FaceTemplates.edge_owner_shell b a
  · exact (B15FaceTemplates.edge_shell_shell a b).mpr (E.base.no_shell_chord hab)
  · exact B15FaceTemplates.edge_shell_deep a b
  · exact False.elim (E.no_owner_deep b a (voronoiDualGraph_symmetric C.centers hab))
  · rw [B15FaceTemplates.edge_comm]
    exact B15FaceTemplates.edge_shell_deep b a
  · exact B15FaceTemplates.edge_deep_deep a b
      (fun he => hab.1 (congrArg E.deep he))

theorem outer_normalized (j : Fin 9) :
    E.normalizedFace (E.base.outerFace j)=B15FaceTemplates.outer E.state j := by
  apply E.normalizedFace_triangle
  change (E.base.outerFace j).val =
    {E.vertex (shellLabel j),E.vertex (shellLabel (next j)),
      E.vertex (ownerLabel (B15SupportTargets.support (stateWord E.state) j))}
  rw [E.vertex_shell,E.vertex_shell,E.vertex_owner,E.word_binding]
  exact E.base.outer_labels j

theorem inner_normalized (j : Fin 9) :
    E.normalizedFace (E.base.innerFace j)=B15FaceTemplates.inner E.state j := by
  apply E.normalizedFace_triangle
  change (E.base.innerFace j).val =
    {E.vertex (shellLabel j),E.vertex (shellLabel (next j)),E.vertex (deepLabel (colors E.state j))}
  rw [E.vertex_shell,E.vertex_shell,E.vertex_deep]
  exact E.inner_labels j

theorem known_subset_actualFaces : B15FaceTemplates.known E.state⊆E.actualFaces := by
  intro f hf
  rcases Finset.mem_union.mp hf with ho | hi
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ho
    exact Finset.mem_image.mpr ⟨E.base.outerFace j,Finset.mem_univ _,E.outer_normalized j⟩
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_image.mpr ⟨E.base.innerFace j,Finset.mem_univ _,E.inner_normalized j⟩

theorem actual_shell_pairs {f : Finset (Fin 27)} (hf : f∈E.actualFaces) :
    B15FaceTemplates.ShellPairs E.state f := by
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hf
  intro j ha hb
  have ha' : E.base.shell j∈g.val := by
    simpa only [E.vertex_shell] using (E.mem_normalizedFace g (shellLabel j)).mp ha
  have hb' : E.base.shell (next j)∈g.val := by
    simpa only [E.vertex_shell] using (E.mem_normalizedFace g (shellLabel (next j))).mp hb
  rcases E.shell_edge_faces j g ha' hb' with rfl | rfl
  · exact Or.inl (E.outer_normalized j)
  · exact Or.inr (E.inner_normalized j)

theorem actualFaces_subset_templates : E.actualFaces⊆B15FaceTemplates.templates E.state := by
  intro f hf
  obtain ⟨a,b,c,hab,hac,hbc,hfval⟩ := Finset.card_eq_three.mp (E.actualFaces_card_three hf)
  subst f
  apply B15FaceTemplates.classify_triangle
  · exact E.actual_edge_permitted (E.actualFaces_pair hf (by simp) (by simp) hab)
  · exact E.actual_edge_permitted (E.actualFaces_pair hf (by simp) (by simp) hbc)
  · exact E.actual_edge_permitted (E.actualFaces_pair hf (by simp) (by simp) hac.symm)
  · exact E.actual_shell_pairs hf

/-- Filtering the complete actual family may be done inside the proved
finite family, provided actual membership is retained. -/
theorem actual_filter (P : Finset (Fin 27) → Prop) [DecidablePred P] :
    E.actualFaces.filter P=
      ((B15FaceTemplates.templates E.state).filter P).filter (fun f => f∈E.actualFaces) := by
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
end DiskCovering.N27.Classification

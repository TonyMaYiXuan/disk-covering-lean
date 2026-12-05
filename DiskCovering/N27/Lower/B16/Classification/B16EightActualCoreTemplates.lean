module

public import DiskCovering.N27.Lower.B16.Classification.B16EightActualFaces
public import DiskCovering.N27.Lower.B16.Classification.B16EightFaceTemplates

@[expose] public section

/-! Complete central-face templates before owner chords are excluded.
Only faces in the actual central block are classified here. All faces
touching a deep site lie in this block, since a deep site has no owner
neighbor. Therefore their incidences are the complete actual incidences. -/
namespace DiskCovering.N27.Classification
open Residual UnitDiskVoronoi ActualFaceGeometry CentralBarrier
open B16EightLayerData B16EightSourceRealization
open scoped Classical
noncomputable section
set_option maxHeartbeats 0

namespace ColoredEightDiagram
variable {R : ℝ} {C : ActualCompetitor R} (E : ColoredEightDiagram C)

theorem shell_nonowner (j : Fin 8) : E.base.shell j∉C.owners :=
  TwoLayerBoundaryCount.mem_interiorSites.mp
    (C.block_subset_nonowners (Finset.mem_inter.mp (E.base.shell_mem j)).1)

theorem outer_normalized (j : Fin 8) :
    E.normalizedFace (E.base.outerFace j)=B16EightFaceTemplates.outer E.state j := by
  apply E.normalizedFace_triangle
  change (E.base.outerFace j).val =
    {E.vertex (shellLabel j),E.vertex (shellLabel (next j)),E.vertex (ownerLabel (support j))}
  rw [E.vertex_shell,E.vertex_shell,E.vertex_owner]
  exact E.base.outer_labels j

theorem inner_normalized (j : Fin 8) :
    E.normalizedFace (E.base.innerFace j)=B16EightFaceTemplates.inner E.state j := by
  apply E.normalizedFace_triangle
  change (E.base.innerFace j).val =
    {E.vertex (shellLabel j),E.vertex (shellLabel (next j)),E.vertex (deepLabel (colors E.state j))}
  rw [E.vertex_shell,E.vertex_shell,E.vertex_deep]
  exact E.inner_labels j

theorem known_subset_actualFaces : B16EightFaceTemplates.known E.state⊆E.actualFaces := by
  intro f hf
  rcases Finset.mem_union.mp hf with ho | hi
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ho
    exact Finset.mem_image.mpr ⟨E.base.outerFace j,Finset.mem_univ _,E.outer_normalized j⟩
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_image.mpr ⟨E.base.innerFace j,Finset.mem_univ _,E.inner_normalized j⟩

theorem actual_shell_pairs {f : Finset (Fin 27)} (hf : f∈E.actualFaces) :
    B16EightFaceTemplates.ShellPairs E.state f := by
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hf
  intro j ha hb
  have ha' : E.base.shell j∈g.val := by
    simpa only [E.vertex_shell] using (E.mem_normalizedFace g (shellLabel j)).mp ha
  have hb' : E.base.shell (next j)∈g.val := by
    simpa only [E.vertex_shell] using (E.mem_normalizedFace g (shellLabel (next j))).mp hb
  rcases E.shell_edge_faces j g ha' hb' with rfl | rfl
  · exact Or.inl (E.outer_normalized j)
  · exact Or.inr (E.inner_normalized j)

theorem actual_block_edge_permitted {a b : Fin 27}
    (hab : VoronoiAdjacent C.centers (E.vertex a) (E.vertex b))
    (ha : 16≤a.val) (hb : 16≤b.val) : B16EightFaceTemplates.edge a b=true := by
  rcases label_cases a with ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩ <;>
    rcases label_cases b with ⟨b,rfl⟩ | ⟨b,rfl⟩ | ⟨b,rfl⟩
  all_goals try { simp only [ownerLabel,Fin.val_castAdd] at ha hb; omega }
  all_goals simp only [E.vertex_shell,E.vertex_deep] at hab
  · exact (B16EightFaceTemplates.edge_shell_shell a b).mpr (E.base.no_shell_chord hab)
  · exact B16EightFaceTemplates.edge_shell_deep a b
  · rw [B16EightFaceTemplates.edge_comm]
    exact B16EightFaceTemplates.edge_shell_deep b a
  · exact B16EightFaceTemplates.edge_deep_deep a b
      (fun he => hab.1 (congrArg E.deep he))

theorem actual_block_template {f : Finset (Fin 27)} (hf : f∈E.actualFaces)
    (hb : B16EightFaceTemplates.inBlock f) : f∈B16EightFaceTemplates.coreCandidates E.state := by
  have htemplate : f∈B16EightFaceTemplates.templates E.state := by
    obtain ⟨a,b,c,hab,hac,hbc,hfval⟩ := Finset.card_eq_three.mp (E.actualFaces_card_three hf)
    subst f
    apply B16EightFaceTemplates.classify_triangle
    · exact E.actual_block_edge_permitted
        (E.actualFaces_pair hf (by simp) (by simp) hab) (hb a (by simp)) (hb b (by simp))
    · exact E.actual_block_edge_permitted
        (E.actualFaces_pair hf (by simp) (by simp) hbc) (hb b (by simp)) (hb c (by simp))
    · exact E.actual_block_edge_permitted
        (E.actualFaces_pair hf (by simp) (by simp) hac.symm) (hb c (by simp)) (hb a (by simp))
    · exact E.actual_shell_pairs hf
  rw [← B16EightFaceTemplates.block_filter]
  exact Finset.mem_filter.mpr ⟨htemplate,hb⟩

theorem actual_block_filter_candidates :
    E.actualFaces.filter B16EightFaceTemplates.inBlock=
      (B16EightFaceTemplates.coreCandidates E.state).filter (fun f => f∈E.actualFaces) := by
  ext f
  simp only [Finset.mem_filter]
  constructor
  · exact fun h => ⟨E.actual_block_template h.1 h.2,h.1⟩
  · intro h
    have hblock := h.1
    rw [← B16EightFaceTemplates.block_filter] at hblock
    exact ⟨h.2,(Finset.mem_filter.mp hblock).2⟩

theorem actual_deep_face_inBlock {f : Finset (Fin 27)} (hf : f∈E.actualFaces)
    (d : Fin 3) (hd : deepLabel d∈f) : B16EightFaceTemplates.inBlock f := by
  intro a ha
  by_contra h
  have halt : a.val<16 := by omega
  let i : Fin 16 := ⟨a.val,halt⟩
  have he : a=ownerLabel i := Fin.ext rfl
  have hne : a≠deepLabel d := by
    intro hx
    have hv := congrArg Fin.val hx
    change a.val=24+d.val at hv
    omega
  have hadj := E.actualFaces_pair hf ha hd hne
  rw [he,E.vertex_owner,E.vertex_deep] at hadj
  exact E.no_owner_deep i d hadj


end ColoredEightDiagram
end
end DiskCovering.N27.Classification

module

public import DiskCovering.N27.Lower.B16.K8.FaceTemplateChecks
public import DiskCovering.N27.Lower.B16.K8.ActualFaces

@[expose] public section

section
/-! Soundness of the finite template predicates and the central-block embedding. -/
namespace DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates
open DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar Elimination.Residual DiskCovering.N27.Lower.Residual

theorem classify_triangle (s : Fin 8) (a b c : Fin 27)
    (hab : edge a b=true) (hbc : edge b c=true) (hca : edge c a=true)
    (hp : ShellPairs s (tri a b c)) : tri a b c∈templates s := by
  have hs := (Finset.checkAll_eq_true _ _).mp classify_checked s (Finset.mem_univ _)
  have ha := (Finset.checkAll_eq_true _ _).mp hs a (Finset.mem_univ _)
  have hb := (Finset.checkAll_eq_true _ _).mp ha b (Finset.mem_univ _)
  have hc := (Finset.checkAll_eq_true _ _).mp hb c (Finset.mem_univ _)
  exact (of_decide_eq_true hc) hab hbc hca hp

theorem deep_face_inBlock (s : Fin 8) (d : Fin 3) (f : Finset (Fin 27))
    (hf : f∈templates s) (hd : deep d∈f) : inBlock f :=
  (of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp (deepMembersChecked s d) f hf)) hd

theorem block_injective : Function.Injective block := by
  intro a b h
  apply Fin.ext
  have hh := congrArg Fin.val h
  change 16+a.val=16+b.val at hh
  omega

@[simp] theorem mem_embed (a : Fin 11) (f : Finset (Fin 11)) : block a∈embed f ↔ a∈f :=
  by
    constructor
    · intro h
      obtain ⟨b,hb,hba⟩ := Finset.mem_image.mp h
      exact block_injective hba ▸ hb
    · intro h
      exact Finset.mem_image.mpr ⟨a,h,rfl⟩

theorem embed_injective : Function.Injective embed := by
  intro f g h
  ext a
  rw [← mem_embed,← mem_embed,h]

@[simp] theorem block_shell (j : Fin 8) : block (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.shell j)=shell j := rfl
@[simp] theorem block_deep (d : Fin 3) : block (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.deep d)=deep d := by
  apply Fin.ext
  change 16+(8+d.val)=24+d.val
  omega

theorem embed_inner (s : Fin 8) (j : Fin 8) :
    embed (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.innerFace s j)=inner s j := by
  simp [embed,DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.innerFace,DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.triangle,inner,tri]

theorem embed_bridge (j : Fin 8) (p : Fin 3) :
    embed (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.bridgeFace j p)=bridge j p := by
  simp [embed,DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.bridgeFace,DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.triangle,bridge,tri]

theorem embed_central :
    embed (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.triangle (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.deep 0)
      (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.deep 1) (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.deep 2))=central := by
  simp [embed,DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.triangle,central,tri]

end DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates
end

section
/-! Complete central-face templates before owner chords are excluded.
Only faces in the actual central block are classified here. All faces
touching a deep site lie in this block, since a deep site has no owner
neighbor. Therefore their incidences are the complete actual incidences. -/
namespace DiskCovering.N27.Lower.B16.K8.Classification
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open Elimination.Residual DiskCovering.N27.Lower.Residual DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceRealization
open scoped Classical
noncomputable section
set_option maxHeartbeats 0

namespace ColoredEightDiagram
variable {R : ℝ} {C : ActualCompetitor R} (E : ColoredEightDiagram C)

theorem shell_nonowner (j : Fin 8) : E.base.shell j∉C.owners :=
  DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp
    (C.block_subset_nonowners (Finset.mem_inter.mp (E.base.shell_mem j)).1)

theorem outer_normalized (j : Fin 8) :
    E.normalizedFace (E.base.outerFace j)=DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.outer E.state j := by
  apply E.normalizedFace_triangle
  change (E.base.outerFace j).val =
    {E.vertex (shellLabel j),E.vertex (shellLabel (next j)),E.vertex (ownerLabel (support j))}
  rw [E.vertex_shell,E.vertex_shell,E.vertex_owner]
  exact E.base.outer_labels j

theorem inner_normalized (j : Fin 8) :
    E.normalizedFace (E.base.innerFace j)=DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.inner E.state j := by
  apply E.normalizedFace_triangle
  change (E.base.innerFace j).val =
    {E.vertex (shellLabel j),E.vertex (shellLabel (next j)),E.vertex (deepLabel (colors E.state j))}
  rw [E.vertex_shell,E.vertex_shell,E.vertex_deep]
  exact E.inner_labels j

theorem known_subset_actualFaces : DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.known E.state⊆E.actualFaces := by
  intro f hf
  rcases Finset.mem_union.mp hf with ho | hi
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ho
    exact Finset.mem_image.mpr ⟨E.base.outerFace j,Finset.mem_univ _,E.outer_normalized j⟩
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_image.mpr ⟨E.base.innerFace j,Finset.mem_univ _,E.inner_normalized j⟩

theorem actual_shell_pairs {f : Finset (Fin 27)} (hf : f∈E.actualFaces) :
    DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.ShellPairs E.state f := by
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
    (ha : 16≤a.val) (hb : 16≤b.val) : DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.edge a b=true := by
  rcases label_cases a with ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩ <;>
    rcases label_cases b with ⟨b,rfl⟩ | ⟨b,rfl⟩ | ⟨b,rfl⟩
  all_goals try { simp only [ownerLabel,Fin.val_castAdd] at ha hb; omega }
  all_goals simp only [E.vertex_shell,E.vertex_deep] at hab
  · exact (DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.edge_shell_shell a b).mpr (E.base.no_shell_chord hab)
  · exact DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.edge_shell_deep a b
  · rw [DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.edge_comm]
    exact DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.edge_shell_deep b a
  · exact DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.edge_deep_deep a b
      (fun he => hab.1 (congrArg E.deep he))

theorem actual_block_template {f : Finset (Fin 27)} (hf : f∈E.actualFaces)
    (hb : DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.inBlock f) : f∈DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.coreCandidates E.state := by
  have htemplate : f∈DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.templates E.state := by
    obtain ⟨a,b,c,hab,hac,hbc,hfval⟩ := Finset.card_eq_three.mp (E.actualFaces_card_three hf)
    subst f
    apply DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.classify_triangle
    · exact E.actual_block_edge_permitted
        (E.actualFaces_pair hf (by simp) (by simp) hab) (hb a (by simp)) (hb b (by simp))
    · exact E.actual_block_edge_permitted
        (E.actualFaces_pair hf (by simp) (by simp) hbc) (hb b (by simp)) (hb c (by simp))
    · exact E.actual_block_edge_permitted
        (E.actualFaces_pair hf (by simp) (by simp) hac.symm) (hb c (by simp)) (hb a (by simp))
    · exact E.actual_shell_pairs hf
  rw [← DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.block_filter]
  exact Finset.mem_filter.mpr ⟨htemplate,hb⟩

theorem actual_block_filter_candidates :
    E.actualFaces.filter DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.inBlock=
      (DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.coreCandidates E.state).filter (fun f => f∈E.actualFaces) := by
  ext f
  simp only [Finset.mem_filter]
  constructor
  · exact fun h => ⟨E.actual_block_template h.1 h.2,h.1⟩
  · intro h
    have hblock := h.1
    rw [← DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.block_filter] at hblock
    exact ⟨h.2,(Finset.mem_filter.mp hblock).2⟩

theorem actual_deep_face_inBlock {f : Finset (Fin 27)} (hf : f∈E.actualFaces)
    (d : Fin 3) (hd : deepLabel d∈f) : DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.inBlock f := by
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
end DiskCovering.N27.Lower.B16.K8.Classification
end

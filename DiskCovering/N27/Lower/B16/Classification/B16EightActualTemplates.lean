module

public import DiskCovering.N27.Lower.B16.Classification.B16EightOwnerChord
public import DiskCovering.N27.Lower.B16.Classification.B16EightFanTheory

@[expose] public section

/-! Only after the actual owner chord exclusion is the narrow full-face
template family valid. The complete original actual atlas is retained. -/
namespace DiskCovering.N27.Classification
open Residual UnitDiskVoronoi ActualFaceGeometry
open B16EightLayerData B16EightSourceRealization
open scoped Classical
noncomputable section
set_option maxHeartbeats 0

namespace TriangularEightDiagram
variable {R : ℝ} {C : ActualCompetitor R} (T : TriangularEightDiagram C)

theorem actual_edge_permitted {a b : Fin 27}
    (hab : VoronoiAdjacent C.centers (T.base.vertex a) (T.base.vertex b)) :
    B16EightFaceTemplates.edge a b=true := by
  rcases ColoredEightDiagram.label_cases a with ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩ <;>
    rcases ColoredEightDiagram.label_cases b with ⟨b,rfl⟩ | ⟨b,rfl⟩ | ⟨b,rfl⟩ <;>
    simp only [T.base.vertex_owner,T.base.vertex_shell,T.base.vertex_deep] at hab
  · exact (B16EightFaceTemplates.edge_owner_owner a b).mpr (T.no_owner_chord hab)
  · exact B16EightFaceTemplates.edge_owner_shell a b
  · exact False.elim (T.base.no_owner_deep a b hab)
  · rw [B16EightFaceTemplates.edge_comm]
    exact B16EightFaceTemplates.edge_owner_shell b a
  · exact (B16EightFaceTemplates.edge_shell_shell a b).mpr (T.base.base.no_shell_chord hab)
  · exact B16EightFaceTemplates.edge_shell_deep a b
  · exact False.elim (T.base.no_owner_deep b a (voronoiDualGraph_symmetric C.centers hab))
  · rw [B16EightFaceTemplates.edge_comm]
    exact B16EightFaceTemplates.edge_shell_deep b a
  · exact B16EightFaceTemplates.edge_deep_deep a b
      (fun he => hab.1 (congrArg T.base.deep he))

theorem actualFaces_subset_templates : T.base.actualFaces⊆B16EightFaceTemplates.templates T.base.state := by
  intro f hf
  obtain ⟨a,b,c,hab,hac,hbc,hfval⟩ := Finset.card_eq_three.mp (T.base.actualFaces_card_three hf)
  subst f
  apply B16EightFaceTemplates.classify_triangle
  · exact T.actual_edge_permitted (T.base.actualFaces_pair hf (by simp) (by simp) hab)
  · exact T.actual_edge_permitted (T.base.actualFaces_pair hf (by simp) (by simp) hbc)
  · exact T.actual_edge_permitted (T.base.actualFaces_pair hf (by simp) (by simp) hac.symm)
  · exact T.base.actual_shell_pairs hf

theorem actual_filter (P : Finset (Fin 27) → Prop) [DecidablePred P] :
    T.base.actualFaces.filter P=
      ((B16EightFaceTemplates.templates T.base.state).filter P).filter
        (fun f => f∈T.base.actualFaces) := by
  ext f
  simp only [Finset.mem_filter]
  constructor
  · exact fun h => ⟨⟨T.actualFaces_subset_templates h.1,h.2⟩,h.1⟩
  · exact fun h => ⟨h.2,h.1.2⟩

end TriangularEightDiagram
end
end DiskCovering.N27.Classification

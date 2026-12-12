module

public import DiskCovering.N27.Lower.B16.K8.OwnerChord
public import DiskCovering.N27.Lower.B16.K8.FanTheory

@[expose] public section

section
/-! Only after the actual owner chord exclusion is the narrow full-face
template family valid. The complete original actual atlas is retained. -/
namespace DiskCovering.N27.Lower.B16.K8.Classification
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.N27.Lower.Residual Elimination.Residual DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry
open DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceRealization
open scoped Classical
noncomputable section
set_option maxHeartbeats 0

namespace TriangularEightDiagram
variable {R : ℝ} {C : ActualCompetitor R} (T : TriangularEightDiagram C)

theorem actual_edge_permitted {a b : Fin 27}
    (hab : VoronoiAdjacent C.centers (T.base.vertex a) (T.base.vertex b)) :
    DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.edge a b=true := by
  rcases DiskCovering.N27.Lower.B16.K8.Classification.ColoredEightDiagram.label_cases a with ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩ <;>
    rcases DiskCovering.N27.Lower.B16.K8.Classification.ColoredEightDiagram.label_cases b with ⟨b,rfl⟩ | ⟨b,rfl⟩ | ⟨b,rfl⟩ <;>
    simp only [T.base.vertex_owner,T.base.vertex_shell,T.base.vertex_deep] at hab
  · exact (DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.edge_owner_owner a b).mpr (T.no_owner_chord hab)
  · exact DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.edge_owner_shell a b
  · exact False.elim (T.base.no_owner_deep a b hab)
  · rw [DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.edge_comm]
    exact DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.edge_owner_shell b a
  · exact (DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.edge_shell_shell a b).mpr (T.base.base.no_shell_chord hab)
  · exact DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.edge_shell_deep a b
  · exact False.elim (T.base.no_owner_deep b a (voronoiDualGraph_symmetric C.centers hab))
  · rw [DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.edge_comm]
    exact DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.edge_shell_deep b a
  · exact DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.edge_deep_deep a b
      (fun he => hab.1 (congrArg T.base.deep he))

theorem actualFaces_subset_templates : T.base.actualFaces⊆DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.templates T.base.state := by
  intro f hf
  obtain ⟨a,b,c,hab,hac,hbc,hfval⟩ := Finset.card_eq_three.mp (T.base.actualFaces_card_three hf)
  subst f
  apply DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.classify_triangle
  · exact T.actual_edge_permitted (T.base.actualFaces_pair hf (by simp) (by simp) hab)
  · exact T.actual_edge_permitted (T.base.actualFaces_pair hf (by simp) (by simp) hbc)
  · exact T.actual_edge_permitted (T.base.actualFaces_pair hf (by simp) (by simp) hac.symm)
  · exact T.base.actual_shell_pairs hf

theorem actual_filter (P : Finset (Fin 27) → Prop) [DecidablePred P] :
    T.base.actualFaces.filter P=
      ((DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.templates T.base.state).filter P).filter
        (fun f => f∈T.base.actualFaces) := by
  ext f
  simp only [Finset.mem_filter]
  constructor
  · exact fun h => ⟨⟨T.actualFaces_subset_templates h.1,h.2⟩,h.1⟩
  · exact fun h => ⟨h.2,h.1.2⟩

end TriangularEightDiagram
end
end DiskCovering.N27.Lower.B16.K8.Classification
end

section
/-! The complete 16-edge outer fan is forced by the actual owner-shell
incidences.  Each shell sees the unique short owner arc determined by
its two actual supports. No annular ordering is assumed. -/
namespace DiskCovering.N27.Lower.B16.K8.Classification
open DiskCovering.N27.Lower.Classification (ActualCompetitor ActualFaceAtlas)
open DiskCovering.N27.Lower.Residual Elimination.Residual DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceRealization
open DiskCovering.N27.Lower.Classification.BoundarySourceRealization (FaceRealized FacesRealized face_of_actual face_of_pair)
open DiskCovering.N27.Lower.B16.K8.Classification.ColoredEightDiagram (incidence)
open scoped Classical
noncomputable section
set_option maxHeartbeats 0

namespace TriangularEightDiagram
variable {R : ℝ} {C : ActualCompetitor R} (T : TriangularEightDiagram C)

def fanMembership (j : Fin 8) (i : Fin 16) : Bool :=
  decide (DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.fan i j∈T.base.actualFaces)

private theorem template_owner (i : Fin 16) : ownerLabel i = DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.owner i := rfl
private theorem template_shell (j : Fin 8) : shellLabel j = DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.shell j := rfl

theorem actual_fan_local (i : Fin 16) (j : Fin 8) :
    T.base.actualFaces.filter (DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.touch (ownerLabel i) (shellLabel j))=
      DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.fanLocal T.base.state i j
        (T.fanMembership j (ownerPrev i)) (T.fanMembership j i) := by
  rw [T.actual_filter,template_owner,template_shell,DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.fan_touch]
  have hk {f : Finset (Fin 27)}
      (hf : f∈(DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.known T.base.state).filter
        (DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.touch (DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.owner i) (DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.shell j))) : f∈T.base.actualFaces :=
    T.base.known_subset_actualFaces (Finset.mem_filter.mp hf).1
  ext f
  have hkf := @hk f
  by_cases hp : DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.fan (ownerPrev i) j∈T.base.actualFaces <;>
    by_cases hn : DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.fan i j∈T.base.actualFaces <;>
    simp [DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.fanLocal,fanMembership,hp,hn] <;> aesop

theorem fan_incidence (i : Fin 16) (j : Fin 8) :
    incidence T.base.actualFaces (ownerLabel i) (shellLabel j)=
      DiskCovering.N27.Lower.B16.K8.Classification.B16EightFanTheory.fanCount j (T.fanMembership j) i := by
  change (T.base.actualFaces.filter (DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.touch (ownerLabel i) (shellLabel j))).card=_
  rw [T.actual_fan_local,DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.fanLocal_card]
  rfl

theorem fan_valid (j : Fin 8) :
    DiskCovering.N27.Lower.B16.K8.Classification.B16EightFanTheory.FanValid j (T.fanMembership j) := by
  constructor
  · intro i
    have hne : shellLabel j≠ownerLabel i := by
      intro h
      have hv := congrArg Fin.val h
      change 16+j.val=i.val at hv
      have hi := i.isLt
      omega
    have h := T.base.incidence_zero_or_two (shellLabel j) (ownerLabel i) hne
      (by simpa only [T.base.vertex_shell] using T.base.shell_nonowner j)
    have he : incidence T.base.actualFaces (shellLabel j) (ownerLabel i) =
        incidence T.base.actualFaces (ownerLabel i) (shellLabel j) :=
      DiskCovering.N27.Lower.Classification.ActualFaceAtlas.incidence_comm _ _ _
    rw [he,T.fan_incidence] at h
    exact h
  · intro i hi
    have hf : DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.fan i j∈T.base.actualFaces := of_decide_eq_true hi
    have hleft : VoronoiAdjacent C.centers
        (T.base.base.owner (DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData.support (prev j)))
        (T.base.base.shell j) := by
      simpa only [T.base.base.next_prev] using T.base.base.support_right_adj (prev j)
    have hright (k : Fin 16) (hk : ownerLabel k∈DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.fan i j) :
        VoronoiAdjacent C.centers (T.base.base.owner k) (T.base.base.shell j) := by
      have hne : ownerLabel k≠shellLabel j := by
        intro h
        have hv := congrArg Fin.val h
        change k.val=16+j.val at hv
        have hlt := k.isLt
        omega
      simpa only [T.base.vertex_owner,T.base.vertex_shell] using
        T.base.actualFaces_pair hf hk
          (by simp [template_shell,DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.fan,DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.tri]) hne
    have hl : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.centers).Adj
        (T.base.base.owner (DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData.support (prev j)))
        (T.base.base.shell j) := hleft
    have hr (k : Fin 16) (hk : ownerLabel k∈DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.fan i j) :
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.centers).Adj (T.base.base.shell j) (T.base.base.owner k) :=
      voronoiDualGraph_symmetric C.centers (hright k hk)
    constructor
    · have hi := hr i (by simp [template_owner,DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.fan,DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.tri])
      exact T.base.base.owner_path_span_two (.cons hl (.cons hi .nil)) (by simp)
    · have hn := hr (ownerNext i) (by simp [template_owner,DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.fan,DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.tri])
      exact T.base.base.owner_path_span_two (.cons hl (.cons hn .nil)) (by simp)

theorem fan_exact (j : Fin 8) :
    T.fanMembership j=DiskCovering.N27.Lower.B16.K8.Classification.B16EightFanTheory.shortFan j :=
  DiskCovering.N27.Lower.B16.K8.Classification.B16EightFanTheory.complete j _ (T.fan_valid j)

theorem fan_actual (i : Fin 16) (j : Fin 8)
    (h : DiskCovering.N27.Lower.B16.K8.Classification.B16EightFanTheory.shortFan j i=true) :
    DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.fan i j∈T.base.actualFaces := by
  have he := congrFun (T.fan_exact j) i
  exact of_decide_eq_true (he.trans h)

theorem fan_realized :
    FacesRealized C T.base.vertex DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceFaces.fan := by
  intro f hf
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hf
  have h := (Finset.mem_filter.mp hij).2
  obtain ⟨g,hg⟩ := T.base.actualFace_exists (T.fan_actual i j h)
  apply face_of_actual C T.base.vertex _ g
  intro a ha
  rw [hg]
  apply Finset.mem_image.mpr
  refine ⟨a,?_,rfl⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with ha | ha | ha
  · have he : a=ownerLabel i := Fin.ext ha
    rw [he]; simp [template_owner,DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.fan,DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.tri]
  · have he : a=ownerLabel (ownerNext i) := Fin.ext ha
    rw [he]; simp [template_owner,DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.fan,DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.tri]
  · have he : a=shellLabel j := Fin.ext ha
    rw [he]; simp [template_shell,DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.fan,DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.tri]


end TriangularEightDiagram
end
end DiskCovering.N27.Lower.B16.K8.Classification
end

section
/-!
The entire B16 eight-shell parent, from its actual partition counts.

The complete short-walk census, forty new folded-support sources and five
original rescue sources force the balanced support. Genuine shell chords
and shared-deep pairs force three deep sites and no attachment. The whole
actual face atlas supplies the complete 32-case central classification;
the 24 paths and all possible owner ears are excluded by physical source
maps. Actual edge incidences then recover all sixteen outer fan faces.
The same labels realize the full balanced triangle moment source, on its
complete continuous deficit domain. No ordering, graph, transport or
continuous-energy premise is supplied to this theorem.
-/
namespace DiskCovering.N27.Lower.B16.K8.Classification
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.N27.Lower.Residual Elimination.Residual DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceRealization
open scoped Classical
noncomputable section

namespace TriangularEightDiagram
variable {R : ℝ} {C : ActualCompetitor R} (T : TriangularEightDiagram C)

theorem excluded (T : TriangularEightDiagram C) : False := by
  apply DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceRealization.excluded C T.base.base.count (fullSource T.triangle)
    T.base.base.relabel T.base.vertex
  · intro j
    rw [T.base.vertex_owner]
    exact T.base.base.owner_binding j
  · change DiskCovering.N27.Lower.Classification.BoundarySourceRealization.FacesRealized C T.base.vertex
      (DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceFaces.source (fullSource T.triangle))
    rw [DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceFaces.full_binding]
    intro f hf
    rcases Finset.mem_union.mp hf with hf | hc
    · rcases Finset.mem_union.mp hf with hs | hfan
      · exact T.base.support_realized f hs
      · exact T.fan_realized f hfan
    · exact T.core_realized f hc

end TriangularEightDiagram

theorem b16_eight_excluded {R : ℝ} (C : ActualCompetitor R)
    (hB : C.owners.card=16) (hk : C.interfaceShell.card=8) : False := by
  obtain ⟨D⟩ := BalancedEightDiagram.exists_actual C hB hk
  obtain ⟨E,_hE⟩ := D.exists_colored
  obtain ⟨T,_hT⟩ := E.exists_triangular
  exact T.excluded

end
end DiskCovering.N27.Lower.B16.K8.Classification
end

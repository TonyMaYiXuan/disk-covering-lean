module

public import DiskCovering.N27.Lower.B16.Classification.B16EightActualTemplates

@[expose] public section

/-! The complete 16-edge outer fan is forced by the actual owner-shell
incidences.  Each shell sees the unique short owner arc determined by
its two actual supports. No annular ordering is assumed. -/
namespace DiskCovering.N27.Classification
open Residual UnitDiskVoronoi ActualFaceGeometry CentralBarrier
open B16EightLayerData B16EightSourceRealization
open BoundarySourceRealization (FaceRealized FacesRealized face_of_actual face_of_pair)
open ColoredEightDiagram (incidence)
open scoped Classical
noncomputable section
set_option maxHeartbeats 0

namespace TriangularEightDiagram
variable {R : ℝ} {C : ActualCompetitor R} (T : TriangularEightDiagram C)

def fanMembership (j : Fin 8) (i : Fin 16) : Bool :=
  decide (B16EightFaceTemplates.fan i j∈T.base.actualFaces)

private theorem template_owner (i : Fin 16) : ownerLabel i = B16EightFaceTemplates.owner i := rfl
private theorem template_shell (j : Fin 8) : shellLabel j = B16EightFaceTemplates.shell j := rfl

theorem actual_fan_local (i : Fin 16) (j : Fin 8) :
    T.base.actualFaces.filter (B16EightFaceTemplates.touch (ownerLabel i) (shellLabel j))=
      B16EightFaceTemplates.fanLocal T.base.state i j
        (T.fanMembership j (ownerPrev i)) (T.fanMembership j i) := by
  rw [T.actual_filter,template_owner,template_shell,B16EightFaceTemplates.fan_touch]
  have hk {f : Finset (Fin 27)}
      (hf : f∈(B16EightFaceTemplates.known T.base.state).filter
        (B16EightFaceTemplates.touch (B16EightFaceTemplates.owner i) (B16EightFaceTemplates.shell j))) : f∈T.base.actualFaces :=
    T.base.known_subset_actualFaces (Finset.mem_filter.mp hf).1
  ext f
  have hkf := @hk f
  by_cases hp : B16EightFaceTemplates.fan (ownerPrev i) j∈T.base.actualFaces <;>
    by_cases hn : B16EightFaceTemplates.fan i j∈T.base.actualFaces <;>
    simp [B16EightFaceTemplates.fanLocal,fanMembership,hp,hn] <;> aesop

theorem fan_incidence (i : Fin 16) (j : Fin 8) :
    incidence T.base.actualFaces (ownerLabel i) (shellLabel j)=
      B16EightFanTheory.fanCount j (T.fanMembership j) i := by
  change (T.base.actualFaces.filter (B16EightFaceTemplates.touch (ownerLabel i) (shellLabel j))).card=_
  rw [T.actual_fan_local,B16EightFaceTemplates.fanLocal_card]
  rfl

theorem fan_valid (j : Fin 8) :
    B16EightFanTheory.FanValid j (T.fanMembership j) := by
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
      ActualFaceAtlas.incidence_comm _ _ _
    rw [he,T.fan_incidence] at h
    exact h
  · intro i hi
    have hf : B16EightFaceTemplates.fan i j∈T.base.actualFaces := of_decide_eq_true hi
    have hleft : VoronoiAdjacent C.centers
        (T.base.base.owner (B16EightLayerData.support (prev j)))
        (T.base.base.shell j) := by
      simpa only [T.base.base.next_prev] using T.base.base.support_right_adj (prev j)
    have hright (k : Fin 16) (hk : ownerLabel k∈B16EightFaceTemplates.fan i j) :
        VoronoiAdjacent C.centers (T.base.base.owner k) (T.base.base.shell j) := by
      have hne : ownerLabel k≠shellLabel j := by
        intro h
        have hv := congrArg Fin.val h
        change k.val=16+j.val at hv
        have hlt := k.isLt
        omega
      simpa only [T.base.vertex_owner,T.base.vertex_shell] using
        T.base.actualFaces_pair hf hk
          (by simp [template_shell,B16EightFaceTemplates.fan,B16EightFaceTemplates.tri]) hne
    have hl : (VoronoiInteriorLink.siteGraph C.centers).Adj
        (T.base.base.owner (B16EightLayerData.support (prev j)))
        (T.base.base.shell j) := hleft
    have hr (k : Fin 16) (hk : ownerLabel k∈B16EightFaceTemplates.fan i j) :
        (VoronoiInteriorLink.siteGraph C.centers).Adj (T.base.base.shell j) (T.base.base.owner k) :=
      voronoiDualGraph_symmetric C.centers (hright k hk)
    constructor
    · have hi := hr i (by simp [template_owner,B16EightFaceTemplates.fan,B16EightFaceTemplates.tri])
      exact T.base.base.owner_path_span_two (.cons hl (.cons hi .nil)) (by simp)
    · have hn := hr (ownerNext i) (by simp [template_owner,B16EightFaceTemplates.fan,B16EightFaceTemplates.tri])
      exact T.base.base.owner_path_span_two (.cons hl (.cons hn .nil)) (by simp)

theorem fan_exact (j : Fin 8) :
    T.fanMembership j=B16EightFanTheory.shortFan j :=
  B16EightFanTheory.complete j _ (T.fan_valid j)

theorem fan_actual (i : Fin 16) (j : Fin 8)
    (h : B16EightFanTheory.shortFan j i=true) :
    B16EightFaceTemplates.fan i j∈T.base.actualFaces := by
  have he := congrFun (T.fan_exact j) i
  exact of_decide_eq_true (he.trans h)

theorem fan_realized :
    FacesRealized C T.base.vertex B16EightSourceFaces.fan := by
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
    rw [he]; simp [template_owner,B16EightFaceTemplates.fan,B16EightFaceTemplates.tri]
  · have he : a=ownerLabel (ownerNext i) := Fin.ext ha
    rw [he]; simp [template_owner,B16EightFaceTemplates.fan,B16EightFaceTemplates.tri]
  · have he : a=shellLabel j := Fin.ext ha
    rw [he]; simp [template_shell,B16EightFaceTemplates.fan,B16EightFaceTemplates.tri]


end TriangularEightDiagram
end
end DiskCovering.N27.Classification

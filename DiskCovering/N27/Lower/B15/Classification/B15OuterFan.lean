module

public import DiskCovering.N27.Lower.B15.Classification.B15ActualTemplates

@[expose] public section

/-! The complete 15-edge outer fan is forced by the actual owner-shell
incidences.  Each shell sees the unique short owner arc determined by
its two actual supports. No annular ordering is assumed. -/
namespace DiskCovering.N27.Classification
open Residual UnitDiskVoronoi ActualFaceGeometry CentralBarrier
open B15LayerData B15SourceRealization
open scoped Classical
noncomputable section
set_option maxHeartbeats 0

namespace ColoredNineShellDiagram
variable {R : ℝ} {C : ActualCompetitor R} (E : ColoredNineShellDiagram C)

def fanMembership (j : Fin 9) (i : Fin 15) : Bool :=
  decide (B15FaceTemplates.fan i j∈E.actualFaces)

private theorem template_owner (i : Fin 15) : ownerLabel i = B15FaceTemplates.owner i := rfl
private theorem template_shell (j : Fin 9) : shellLabel j = B15FaceTemplates.shell j := rfl

theorem actual_fan_local (i : Fin 15) (j : Fin 9) :
    E.actualFaces.filter (B15FaceTemplates.touch (ownerLabel i) (shellLabel j))=
      B15FaceTemplates.fanLocal E.state i j
        (E.fanMembership j (ownerPrev i)) (E.fanMembership j i) := by
  rw [E.actual_filter,template_owner,template_shell,B15FaceTemplates.fan_touch]
  have hk {f : Finset (Fin 27)}
      (hf : f∈(B15FaceTemplates.known E.state).filter
        (B15FaceTemplates.touch (B15FaceTemplates.owner i) (B15FaceTemplates.shell j))) : f∈E.actualFaces :=
    E.known_subset_actualFaces (Finset.mem_filter.mp hf).1
  ext f
  have hkf := @hk f
  by_cases hp : B15FaceTemplates.fan (ownerPrev i) j∈E.actualFaces <;>
    by_cases hn : B15FaceTemplates.fan i j∈E.actualFaces <;>
    simp [B15FaceTemplates.fanLocal,fanMembership,hp,hn] <;> aesop

theorem fan_incidence (i : Fin 15) (j : Fin 9) :
    incidence E.actualFaces (ownerLabel i) (shellLabel j)=
      B15CentralGrammar.fanCount (stateWord E.state) j (E.fanMembership j) i := by
  change (E.actualFaces.filter (B15FaceTemplates.touch (ownerLabel i) (shellLabel j))).card=_
  rw [E.actual_fan_local,B15FaceTemplates.fanLocal_card]
  rfl

theorem shell_nonowner (j : Fin 9) : E.base.shell j∉C.owners :=
  TwoLayerBoundaryCount.mem_interiorSites.mp
    (C.block_subset_nonowners (Finset.mem_inter.mp (E.base.shell_mem j)).1)

theorem fan_valid (j : Fin 9) :
    B15CentralGrammar.FanValid (stateWord E.state) j (E.fanMembership j) := by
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
    have hf : B15FaceTemplates.fan i j∈E.actualFaces := of_decide_eq_true hi
    have hleft : VoronoiAdjacent C.centers
        (E.base.owner (B15SupportTargets.support (stateWord E.state) (prev j)))
        (E.base.shell j) := by
      rw [E.word_binding]
      simpa only [E.base.next_prev] using E.base.support_right_adj (prev j)
    have hright (k : Fin 15) (hk : ownerLabel k∈B15FaceTemplates.fan i j) :
        VoronoiAdjacent C.centers (E.base.owner k) (E.base.shell j) := by
      have hne : ownerLabel k≠shellLabel j := by
        intro h
        have hv := congrArg Fin.val h
        change k.val=15+j.val at hv
        have hlt := k.isLt
        omega
      simpa only [E.vertex_owner,E.vertex_shell] using
        E.actualFaces_pair hf hk (by simp [template_shell,B15FaceTemplates.fan,B15FaceTemplates.tri]) hne
    have hl : (VoronoiInteriorLink.siteGraph C.centers).Adj
        (E.base.owner (B15SupportTargets.support (stateWord E.state) (prev j)))
        (E.base.shell j) := hleft
    have hr (k : Fin 15) (hk : ownerLabel k∈B15FaceTemplates.fan i j) :
        (VoronoiInteriorLink.siteGraph C.centers).Adj (E.base.shell j) (E.base.owner k) :=
      voronoiDualGraph_symmetric C.centers (hright k hk)
    constructor
    · have hi := hr i (by simp [template_owner,B15FaceTemplates.fan,B15FaceTemplates.tri])
      exact E.base.owner_path_span_two (.cons hl (.cons hi .nil)) (by simp)
    · have hn := hr (ownerNext i) (by simp [template_owner,B15FaceTemplates.fan,B15FaceTemplates.tri])
      exact E.base.owner_path_span_two (.cons hl (.cons hn .nil)) (by simp)

theorem fan_exact (j : Fin 9) :
    E.fanMembership j=B15CentralGrammar.shortFan (stateWord E.state) j :=
  B15CentralGrammar.outerFan_complete _ j _ (E.fan_valid j)

theorem fan_actual (i : Fin 15) (j : Fin 9)
    (h : B15CentralGrammar.shortFan (stateWord E.state) j i=true) :
    B15FaceTemplates.fan i j∈E.actualFaces := by
  have he := congrFun (E.fan_exact j) i
  exact of_decide_eq_true (he.trans h)

theorem fan_realized :
    FacesRealized C E.vertex (B15SourceFaces.fan (stateWord E.state)) := by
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
    rw [he]; simp [template_owner,B15FaceTemplates.fan,B15FaceTemplates.tri]
  · have he : a=ownerLabel (ownerNext i) := Fin.ext ha
    rw [he]; simp [template_owner,B15FaceTemplates.fan,B15FaceTemplates.tri]
  · have he : a=shellLabel j := Fin.ext ha
    rw [he]; simp [template_shell,B15FaceTemplates.fan,B15FaceTemplates.tri]


end ColoredNineShellDiagram
end
end DiskCovering.N27.Classification

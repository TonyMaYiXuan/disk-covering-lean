module

public import DiskCovering.N27.Lower.Classification.Bundle07
meta import DiskCovering.N27.Lower.Classification.Bundle07
public import DiskCovering.N27.Lower.B16.K8.SourceRealization
meta import DiskCovering.N27.Lower.B16.K8.SourceRealization
public import DiskCovering.N27.Lower.B16.Elimination.EightRescue
meta import DiskCovering.N27.Lower.B16.Elimination.EightRescue

@[expose] public section


/-! The balanced support word on the actual complete central boundary.
The cycle transport, actual faces and short paths come from the common
ActualBoundaryDiagram. Only the B16 finite arithmetic is specialized. -/
namespace DiskCovering.N27.Lower.B16.K8.Classification
open DiskCovering.N27.Lower.Classification (ActualBoundaryDiagram ActualCompetitor)
open DiskCovering.Geometry.Basic (length)
open Elimination.Residual DiskCovering.N27.Lower.Residual DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceRealization
open DiskCovering.N27.Lower.Classification.BoundarySourceRealization (FaceRealized FacesRealized face_of_actual face_of_pair)
open scoped Classical
noncomputable section

structure BalancedEightDiagram {R : ℝ} (C : ActualCompetitor R) where
  owner_count : C.owners.card=16
  shell_count : C.interfaceShell.card=8
  relabel : Elimination.Residual.B16EightRelabel.Data
  support_binding : Elimination.Residual.B16EightRelabel.Relabels relabel B16EightLayerData.support
    (DiskCovering.N27.Lower.Classification.BoundaryLabels.support C owner_count shell_count)

namespace BalancedEightDiagram
variable {R : ℝ} {C : ActualCompetitor R} (D : BalancedEightDiagram C)

def diagram : ActualBoundaryDiagram C DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData.support where
  owner_count := D.owner_count
  shell_count := D.shell_count
  relabel := Elimination.Residual.B16EightRelabel.toBoundary D.relabel
  support_binding := D.support_binding

abbrev count := D.diagram.count
abbrev owner := D.diagram.owner
abbrev shell := D.diagram.shell
abbrev outerFace := D.diagram.outerFace
abbrev innerFace := D.diagram.innerFace
theorem owner_binding (i : Fin 16) : D.owner i=
    Residual.CompetitorGeometry.owner C D.count (Elimination.Residual.B16EightRelabel.owner D.relabel i) :=
  D.diagram.owner_binding i
theorem owner_injective : Function.Injective D.owner := D.diagram.owner_injective
theorem shell_injective : Function.Injective D.shell := D.diagram.shell_injective
theorem owner_ne_shell (i : Fin 16) (j : Fin 8) : D.owner i≠D.shell j := D.diagram.owner_ne_shell i j
theorem owner_mem (i : Fin 16) : D.owner i∈C.owners := D.diagram.owner_mem i
theorem shell_mem (j : Fin 8) : D.shell j∈C.interfaceShell := D.diagram.shell_mem j
theorem owner_surjective {v : Fin C.siteCount} (hv : v∈C.owners) :
    ∃ i : Fin 16,D.owner i=v := D.diagram.owner_surjective hv
theorem shell_surjective {v : Fin C.siteCount} (hv : v∈C.interfaceShell) :
    ∃ j : Fin 8,D.shell j=v := D.diagram.shell_surjective hv
theorem outer_labels (j : Fin 8) : (D.outerFace j).val=
    {D.shell j,D.shell (next j),D.owner (DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData.support j)} := by
  simpa only [Elimination.Residual.B16EightRelabel.rotate_shell, DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData.next] using D.diagram.outer_labels j
theorem inner_members (j : Fin 8) :
    D.shell j∈(D.innerFace j).val ∧ D.shell (next j)∈(D.innerFace j).val := by
  simpa only [Elimination.Residual.B16EightRelabel.rotate_shell, DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData.next] using D.diagram.inner_members j
theorem inner_subset (j : Fin 8) : (D.innerFace j).val⊆C.block := D.diagram.inner_subset j
theorem next_prev (_D : BalancedEightDiagram C) (j : Fin 8) : next (prev j)=j := by
  have h : ∀ j : Fin 8,next (prev j)=j := by native_decide
  exact h j
theorem next_ne (D : BalancedEightDiagram C) (j : Fin 8) : j≠next j := by
  simpa only [Elimination.Residual.B16EightRelabel.rotate_shell, DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData.next] using D.diagram.next_ne j
theorem support_left_adj (j : Fin 8) :
    VoronoiAdjacent C.centers (D.owner (DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData.support j)) (D.shell j) :=
  D.diagram.support_left_adj j
theorem support_right_adj (j : Fin 8) :
    VoronoiAdjacent C.centers (D.owner (DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData.support j)) (D.shell (next j)) := by
  simpa only [Elimination.Residual.B16EightRelabel.rotate_shell, DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData.next] using D.diagram.support_right_adj j

def vertex (deep : Fin 3 → Fin C.siteCount) (v : Fin 27) : Fin C.siteCount :=
  if h : v.val<16 then D.owner ⟨v.val,h⟩ else
  if h' : v.val<24 then D.shell ⟨v.val-16,by omega⟩
  else deep ⟨v.val-24,by omega⟩

@[simp] theorem vertex_owner (deep : Fin 3 → Fin C.siteCount) (i : Fin 16) :
    D.vertex deep (DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceRealization.ownerLabel i)=D.owner i := by
  simp [vertex,DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceRealization.ownerLabel,i.isLt]
@[simp] theorem vertex_shell (deep : Fin 3 → Fin C.siteCount) (j : Fin 8) :
    D.vertex deep (shellLabel j)=D.shell j := by
  have h0 : ¬16+j.val<16 := by omega
  have h1 : 16+j.val<24 := by omega
  simp [vertex,shellLabel,h0,h1]
@[simp] theorem vertex_deep (deep : Fin 3 → Fin C.siteCount) (j : Fin 3) :
    D.vertex deep (deepLabel j)=deep j := by
  have h0 : ¬24+j.val<16 := by omega
  have h1 : ¬24+j.val<24 := by omega
  simp [vertex,deepLabel,h0,h1]

theorem support_realized (deep : Fin 3 → Fin C.siteCount) :
    DiskCovering.N27.Lower.Classification.BoundarySourceRealization.FacesRealized C (D.vertex deep) DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceFaces.support := by
  rintro F hF
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hF
  apply face_of_actual C (D.vertex deep) _ (D.outerFace j)
  intro a ha
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with ha | ha | ha
  · have he : a=shellLabel j := Fin.ext ha
    rw [he,D.vertex_shell,D.outer_labels]; simp
  · have he : a=shellLabel (next j) := Fin.ext ha
    rw [he,D.vertex_shell,D.outer_labels]; simp
  · have he : a=DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceRealization.ownerLabel (DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData.support j) := by
      exact Fin.ext ha
    rw [he,D.vertex_owner,D.outer_labels]; simp

theorem owner_span_invariant (r : Elimination.Residual.B16EightRelabel.Data) (i j : Fin 16) :
    DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan (Elimination.Residual.B16EightRelabel.owner r i) (Elimination.Residual.B16EightRelabel.owner r j)=
      DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan i j := by
  have h : ∀ rev : Bool,∀ base i j : Fin 16,
    DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan (Elimination.Residual.B16EightRelabel.owner ⟨rev,base,false,0⟩ i)
      (Elimination.Residual.B16EightRelabel.owner ⟨rev,base,false,0⟩ j)=DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan i j := by native_decide
  exact h r.ownerReverse r.ownerBase i j

theorem owner_path_span_three {u v : Fin 16}
    (p : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.centers).Walk (D.owner u) (D.owner v))
    (hp : p.length≤3) : DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan u v≤6 := by
  have h := D.diagram.owner_path_span_three (by decide : 16≤16) p hp
  change DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan (Elimination.Residual.B16EightRelabel.owner D.relabel u)
    (Elimination.Residual.B16EightRelabel.owner D.relabel v)≤6 at h
  rwa [owner_span_invariant] at h

theorem no_shell_chord {a b : Fin 8} (hab : VoronoiAdjacent C.centers (D.shell a) (D.shell b)) :
    next a=b ∨ next b=a := by
  by_contra hh
  have ha : next a≠b := fun h => hh (Or.inl h)
  have hb : next b≠a := fun h => hh (Or.inr h)
  have hab' : a≠b := fun h => hab.1 (congrArg D.shell h)
  have allowed : AllowedChord a b := by
    refine ⟨hab',ha,hb,?_⟩
    intro u hu v hv
    have near (j : Fin 8) (o : Fin 16)
        (ho : o∈({DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData.support (prev j),DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData.support j} : Finset (Fin 16))) :
        VoronoiAdjacent C.centers (D.owner o) (D.shell j) := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at ho
      rcases ho with rfl | rfl
      · simpa only [D.next_prev] using D.support_right_adj (prev j)
      · exact D.support_left_adj j
    let p : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.centers).Walk (D.owner u) (D.owner v) :=
      .cons (near a u hu) (.cons hab (.cons
        (voronoiDualGraph_symmetric C.centers (near b v hv)) .nil))
    exact D.owner_path_span_three p (Nat.le_refl 3)
  obtain ⟨e,hends⟩ := chords_complete a b allowed
  let deep : Fin 3 → Fin C.siteCount := fun _ => C.originLabel
  apply DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceRealization.excluded C D.count (chordSource e) D.relabel (D.vertex deep)
  · intro i
    rw [D.vertex_owner]
    exact D.owner_binding i
  · change DiskCovering.N27.Lower.Classification.BoundarySourceRealization.FacesRealized C (D.vertex deep)
      (DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceFaces.source (chordSource e))
    rw [DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceFaces.chord_binding]
    intro f hf
    rcases Finset.mem_union.mp hf with hs | hx
    · exact D.support_realized deep f hs
    · have hfx : f={16+(chordEnds e).1.val,16+(chordEnds e).2.val} := by simpa using hx
      subst f
      apply face_of_pair C (D.vertex deep) (shellLabel (chordEnds e).1) (shellLabel (chordEnds e).2)
      rw [D.vertex_shell,D.vertex_shell]
      rcases hends with he | he
      · rw [he]
        exact Or.inr hab
      · rw [he]
        exact Or.inr (voronoiDualGraph_symmetric C.centers hab)

theorem exists_actual (C : ActualCompetitor R) (hB : C.owners.card=16)
    (hk : C.interfaceShell.card=8) : Nonempty (BalancedEightDiagram C) := by
  obtain ⟨r,hr⟩ := Elimination.Residual.B16EightRescue.actual_balanced C hB hk
  have hs : Elimination.Residual.B16EightTargets.support 5=DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData.support := by
    funext j
    exact Elimination.Residual.B16EightTargets.balanced j
  exact ⟨⟨hB,hk,r,by simpa only [hs] using hr⟩⟩


end BalancedEightDiagram
end
end DiskCovering.N27.Lower.B16.K8.Classification

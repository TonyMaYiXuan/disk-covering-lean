module

public import DiskCovering.N27.Lower.B14.Classification.B14TenLayerData
meta import DiskCovering.N27.Lower.B14.Classification.B14TenLayerData
public import DiskCovering.N27.Lower.Classification.BoundaryChordFaces
meta import DiskCovering.N27.Lower.Classification.BoundaryChordFaces
public import DiskCovering.N27.Lower.B14.Residual.B14TenSupportClassification
meta import DiskCovering.N27.Lower.B14.Residual.B14TenSupportClassification

@[expose] public section


/-! The eighteen surviving support words on the original ten-site shell.
One owner transport, one shell transport and one physical vertex map are
retained through every ordinary source.  Chords are deduced from actual
adjacencies, then excluded by full closed-angle energy certificates. -/
namespace DiskCovering.N27.Classification
open Residual UnitDiskVoronoi ActualFaceGeometry CentralBarrier
open B14TenLayerData BoundarySourceRealization
open scoped Classical
noncomputable section

structure ActualTenShellDiagram {R : ℝ} (C : ActualCompetitor R) where
  owner_count : C.owners.card=14
  shell_count : C.interfaceShell.card=10
  word : Fin 18
  relabel : B14TenRelabel.Data
  support_binding : B14TenRelabel.Relabels relabel (B14TenTargets.support word)
    (BoundaryLabels.support C owner_count shell_count)

namespace ActualTenShellDiagram
variable {R : ℝ} {C : ActualCompetitor R} (D : ActualTenShellDiagram C)

def boundary : ActualBoundaryDiagram C (B14TenTargets.support D.word) where
  owner_count := D.owner_count
  shell_count := D.shell_count
  relabel := B14TenRelabel.toBoundary D.relabel
  support_binding := D.support_binding

abbrev count := D.boundary.count
abbrev owner := D.boundary.owner
abbrev shell := D.boundary.shell
abbrev outerFace := D.boundary.outerFace
abbrev innerFace := D.boundary.innerFace

def shellLabel (j : Fin 10) : Fin 27 := ⟨14+j.val,by omega⟩
def deepLabel (j : Fin 3) : Fin 27 := ⟨24+j.val,by omega⟩
def vertex (deep : Fin 3 → Fin C.siteCount) (v : Fin 27) : Fin C.siteCount :=
  if h : v.val<14 then D.owner ⟨v.val,h⟩ else
  if h' : v.val<24 then D.shell ⟨v.val-14,by omega⟩ else deep ⟨v.val-24,by omega⟩

@[simp] theorem vertex_owner (deep : Fin 3 → Fin C.siteCount) (i : Fin 14) :
    D.vertex deep (ownerLabel i)=D.owner i := by
  have hi : i.val<27 := by omega
  simp [vertex,ownerLabel,label,Nat.mod_eq_of_lt hi,i.isLt]
@[simp] theorem vertex_shell (deep : Fin 3 → Fin C.siteCount) (j : Fin 10) :
    D.vertex deep (shellLabel j)=D.shell j := by
  have h0 : ¬14+j.val<14 := by omega
  have h1 : 14+j.val<24 := by omega
  simp [vertex,shellLabel,h0,h1]
@[simp] theorem vertex_deep (deep : Fin 3 → Fin C.siteCount) (j : Fin 3) :
    D.vertex deep (deepLabel j)=deep j := by
  have h0 : ¬24+j.val<14 := by omega
  have h1 : ¬24+j.val<24 := by omega
  simp [vertex,deepLabel,h0,h1]

theorem outer_labels (j : Fin 10) : (D.outerFace j).val=
    {D.shell j,D.shell (next j),D.owner (B14TenTargets.support D.word j)} := by
  simpa only [B14TenRelabel.rotate_shell] using D.boundary.outer_labels j

theorem support_realized (deep : Fin 3 → Fin C.siteCount) :
    FacesRealized C (D.vertex deep) (supportFaces D.word) := by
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
  · have he : a=ownerLabel (B14TenTargets.support D.word j) := by
      apply Fin.ext
      exact ha.trans (Nat.mod_eq_of_lt (by have h := (B14TenTargets.support D.word j).isLt; omega)).symm
    rw [he,D.vertex_owner,D.outer_labels]; simp

theorem chord_realized (deep : Fin 3 → Fin C.siteCount) (p : Fin 10 × Fin 10)
    (hp : VoronoiAdjacent C.centers (D.shell p.1) (D.shell p.2)) :
    FaceRealized C (D.vertex deep) (chordFace p) := by
  apply face_of_pair C (D.vertex deep) (shellLabel p.1) (shellLabel p.2)
  rw [D.vertex_shell,D.vertex_shell]
  exact Or.inr hp

theorem source_excluded (i : Fin 556) (deep : Fin 3 → Fin C.siteCount)
    (hf : FacesRealized C (D.vertex deep) (sourceFaces i)) : False := by
  apply BoundarySourceRealization.excluded C D.count (AdditionalOrdinary.B14Ten.entries i)
    (AdditionalOrdinary.B14Ten.actual_check i) (B14TenRelabel.toBoundary D.relabel)
    (by simpa only [AdditionalOrdinary.B14Ten.data_binding i] using
      source_map_check i D.relabel) (D.vertex deep)
  · intro j
    rw [D.vertex_owner]
    exact D.boundary.owner_binding j
  · simpa only [sourceFaces,AdditionalOrdinary.B14Ten.data_binding i] using hf

theorem owner_span_invariant (r : B14TenRelabel.Data) (i j : Fin 14) :
    ShortPaths.cyclicSpan (B14TenRelabel.owner r i) (B14TenRelabel.owner r j)=
      ShortPaths.cyclicSpan i j := by
  have h : ∀ reverse : Bool,∀ base i j : Fin 14,
      ShortPaths.cyclicSpan (B14TenRelabel.owner ⟨reverse,base,false,0⟩ i)
        (B14TenRelabel.owner ⟨reverse,base,false,0⟩ j)=ShortPaths.cyclicSpan i j := by native_decide
  exact h r.ownerReverse r.ownerBase i j

theorem owner_path_span_three {u v : Fin 14}
    (p : (VoronoiInteriorLink.siteGraph C.centers).Walk (D.owner u) (D.owner v))
    (hp : p.length≤3) : ShortPaths.cyclicSpan u v≤4 := by
  have h := D.boundary.owner_path_span_three (by decide : 14≤16) p hp
  change ShortPaths.cyclicSpan (B14TenRelabel.owner D.relabel u)
    (B14TenRelabel.owner D.relabel v)≤4 at h
  rwa [owner_span_invariant] at h

theorem shell_chord_remaining {a b : Fin 10}
    (hab : VoronoiAdjacent C.centers (D.shell a) (D.shell b))
    (hn : ¬(next a=b ∨ next b=a)) :
    ∃ e : Fin 4,remainingWord e=D.word ∧ (remainingEnds e=(a,b) ∨ remainingEnds e=(b,a)) := by
  have hne : a≠b := fun h => hab.1 (congrArg D.shell h)
  have allowed : AllowedChord D.word a b := by
    refine ⟨hne,(fun h => hn (Or.inl h)),(fun h => hn (Or.inr h)),?_⟩
    intro u hu v hv
    have near (j : Fin 10) (o : Fin 14)
        (ho : o∈({B14TenTargets.support D.word (prev j),B14TenTargets.support D.word j} : Finset (Fin 14))) :
        VoronoiAdjacent C.centers (D.owner o) (D.shell j) := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at ho
      rcases ho with rfl | rfl
      · simpa only [B14TenRelabel.rotate_shell,next_prev] using D.boundary.support_right_adj (prev j)
      · exact D.boundary.support_left_adj j
    let p : (VoronoiInteriorLink.siteGraph C.centers).Walk (D.owner u) (D.owner v) :=
      .cons (near a u hu) (.cons hab (.cons
        (voronoiDualGraph_symmetric C.centers (near b v hv)) .nil))
    exact D.owner_path_span_three p (Nat.le_refl 3)
  rcases chords_complete D.word a b allowed with ⟨e,he,hends⟩ | h
  · exfalso
    let deep : Fin 3 → Fin C.siteCount := fun _ => C.originLabel
    apply D.source_excluded (chordSource e) deep
    rw [chord_source_faces,he]
    intro f hf
    rcases Finset.mem_union.mp hf with hs | hx
    · exact D.support_realized deep f hs
    · have hfx : f=chordFace (chordEnds e) := by simpa only [Finset.mem_singleton] using hx
      subst f
      apply D.chord_realized
      rcases hends with hends | hends
      · simpa only [hends] using hab
      · rw [hends]
        exact voronoiDualGraph_symmetric C.centers hab
  · exact h

def actualFlags (i : Fin 4) : Bool := decide (remainingWord i=D.word ∧
  VoronoiAdjacent C.centers (D.shell (remainingEnds i).1) (D.shell (remainingEnds i).2))

theorem actualFlags_good : GoodFlags D.word D.actualFlags := by
  refine ⟨?_,?_⟩
  · intro i hi
    exact (of_decide_eq_true hi).1
  · rintro ⟨h0,h1⟩
    have hs0 := of_decide_eq_true h0
    have hs1 := of_decide_eq_true h1
    have hw : (6 : Fin 18)=D.word := hs0.1
    let deep : Fin 3 → Fin C.siteCount := fun _ => C.originLabel
    apply D.source_excluded 247 deep
    rw [double_source_faces,hw]
    intro f hf
    rcases Finset.mem_union.mp hf with hs | hx
    · exact D.support_realized deep f hs
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact D.chord_realized deep _ hs0.2
      · exact D.chord_realized deep _ hs1.2


end ActualTenShellDiagram

structure ChordedTenShellDiagram {R : ℝ} (C : ActualCompetitor R) where
  base : ActualTenShellDiagram C
  state : Fin 22
  word_binding : caseWord state=base.word
  flags_binding : base.actualFlags=caseFlags state

namespace ActualTenShellDiagram
variable {R : ℝ} {C : ActualCompetitor R} (D : ActualTenShellDiagram C)
theorem exists_chorded : ∃ E : ChordedTenShellDiagram C,E.base=D := by
  obtain ⟨c,hw,hf⟩ := flags_complete D.word D.actualFlags D.actualFlags_good
  exact ⟨⟨D,c,hw,hf⟩,rfl⟩
end ActualTenShellDiagram
end
end DiskCovering.N27.Classification

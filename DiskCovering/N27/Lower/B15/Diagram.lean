module

public import DiskCovering.N27.Lower.B15.SourceRealization
meta import DiskCovering.N27.Lower.B15.SourceRealization

@[expose] public section


/-! The surviving support word is realized on the original complete
central boundary by one owner dihedral map and one shell dihedral map.
Every subsequent network uses these same site labels. This input is
constructed by B15SupportClassification.actual_survivor. -/
namespace DiskCovering.N27.Lower.B15.Classification
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N27.Lower.Residual DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.N27.Lower.B15.Classification.B15LayerData DiskCovering.N27.Lower.B15.Classification.B15SourceRealization
open scoped Classical
noncomputable section

structure ActualNineShellDiagram {R : ℝ} (C : ActualCompetitor R) where
  owner_count : C.owners.card=15
  shell_count : C.interfaceShell.card=9
  word : Fin 15
  relabel : Elimination.Residual.B15SupportRelabel.Data
  support_binding : Elimination.Residual.B15SupportRelabel.Relabels relabel (Elimination.Residual.B15SupportTargets.support word)
    (DiskCovering.N27.Lower.Classification.BoundaryLabels.support C owner_count shell_count)

namespace ActualNineShellDiagram
variable {R : ℝ} {C : ActualCompetitor R} (D : ActualNineShellDiagram C)

include D in
theorem count : C.ownerCycle.count=15 := C.ownerCycle_count.trans D.owner_count

def owner (i : Fin 15) : Fin C.siteCount :=
  DiskCovering.N27.Lower.Classification.BoundaryLabels.center C D.owner_count D.shell_count
    (DiskCovering.N27.Lower.Classification.BoundaryLabels.ownerLabel (Elimination.Residual.B15SupportRelabel.owner D.relabel i))

def shell (j : Fin 9) : Fin C.siteCount :=
  DiskCovering.N27.Lower.Classification.BoundaryLabels.center C D.owner_count D.shell_count
    (DiskCovering.N27.Lower.Classification.BoundaryLabels.shellLabel (Elimination.Residual.B15SupportRelabel.shell D.relabel j))

def outerFace (j : Fin 9) : C.Face :=
  DiskCovering.N27.Lower.Classification.BoundaryLabels.face C D.shell_count (Elimination.Residual.B15SupportRelabel.edge D.relabel j)

def innerFace (j : Fin 9) : C.Face :=
  C.actualBoundary.insideFace (DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv C D.shell_count
    (Elimination.Residual.B15SupportRelabel.edge D.relabel j))

theorem shell_rotate (j : Fin 9) : finRotate 9 j=next j := by
  apply Fin.ext
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  rfl

theorem owner_binding (i : Fin 15) : D.owner i=
    Residual.CompetitorGeometry.owner C D.count (Elimination.Residual.B15SupportRelabel.owner D.relabel i) := by
  rw [owner,DiskCovering.N27.Lower.Classification.BoundaryLabels.center_owner]
  rfl

theorem owner_injective : Function.Injective D.owner := by
  intro a b hab
  have h := DiskCovering.N27.Lower.Classification.BoundaryLabels.center_injective C D.owner_count D.shell_count hab
  have hv := congrArg Fin.val h
  exact (Elimination.Residual.B15SupportRelabel.ownerEquiv D.relabel).injective (Fin.ext hv)

theorem shell_injective : Function.Injective D.shell := by
  intro a b hab
  simp only [shell, DiskCovering.N27.Lower.Classification.BoundaryLabels.center_shell] at hab
  exact (Elimination.Residual.B15SupportRelabel.shellEquiv D.relabel).injective
    ((DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv C D.shell_count).injective (C.actualBoundary.vertex.injective hab))

theorem owner_ne_shell (i : Fin 15) (j : Fin 9) : D.owner i≠D.shell j := by
  simpa only [owner, shell, DiskCovering.N27.Lower.Classification.BoundaryLabels.center_owner, DiskCovering.N27.Lower.Classification.BoundaryLabels.center_shell] using
    DiskCovering.N27.Lower.Classification.BoundaryLabels.owner_ne_shell C D.owner_count D.shell_count
      (Elimination.Residual.B15SupportRelabel.owner D.relabel i) (Elimination.Residual.B15SupportRelabel.shell D.relabel j)

theorem owner_mem (i : Fin 15) : D.owner i∈C.owners := by
  rw [owner,DiskCovering.N27.Lower.Classification.BoundaryLabels.center_owner]
  exact (C.ownerCycle_exact _).mpr ⟨_,rfl⟩

theorem owner_surjective {v : Fin C.siteCount} (hv : v∈C.owners) :
    ∃ i : Fin 15, D.owner i=v := by
  obtain ⟨k,hk⟩ := (C.ownerCycle_exact v).mp hv
  let e : Fin 15 ≃ Fin C.ownerCycle.count :=
    (Elimination.Residual.B15SupportRelabel.ownerEquiv D.relabel).trans (finCongr D.count.symm)
  obtain ⟨i,hi⟩ := e.surjective k
  refine ⟨i,?_⟩
  rw [owner,DiskCovering.N27.Lower.Classification.BoundaryLabels.center_owner]
  change C.ownerCycle.owner (e i)=v
  rw [hi,hk]

theorem shell_mem (j : Fin 9) : D.shell j∈C.interfaceShell := by
  rw [shell,DiskCovering.N27.Lower.Classification.BoundaryLabels.center_shell]
  exact C.actualBoundary.vertex_mem _

theorem shell_surjective {v : Fin C.siteCount} (hv : v∈C.interfaceShell) :
    ∃ j : Fin 9, D.shell j=v := by
  rw [← C.actualBoundary_vertex_image] at hv
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hv
  obtain ⟨a,ha⟩ := (DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv C D.shell_count).surjective k
  obtain ⟨j,hj⟩ := (Elimination.Residual.B15SupportRelabel.shellEquiv D.relabel).surjective a
  refine ⟨j,?_⟩
  simp only [shell, DiskCovering.N27.Lower.Classification.BoundaryLabels.center_shell]
  change C.actualBoundary.vertex ((DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv C D.shell_count)
    ((Elimination.Residual.B15SupportRelabel.shellEquiv D.relabel) j)) = v
  rw [hj,ha,hk]

theorem outer_labels (j : Fin 9) : (D.outerFace j).val=
    {D.shell j,D.shell (next j),D.owner (Elimination.Residual.B15SupportTargets.support D.word j)} := by
  have h := DiskCovering.N27.Lower.Classification.BoundaryLabels.face_labels C D.owner_count D.shell_count
    (Elimination.Residual.B15SupportRelabel.edge D.relabel j)
  rw [D.support_binding j,shell_rotate] at h
  rcases Elimination.Residual.B15SupportRelabel.shell_edge D.relabel j with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · change Elimination.Residual.B15SupportRelabel.shell D.relabel (next j) = next (Elimination.Residual.B15SupportRelabel.edge D.relabel j) at hb
    simpa only [outerFace,shell,owner,ha,hb] using h
  · change Elimination.Residual.B15SupportRelabel.shell D.relabel j = next (Elimination.Residual.B15SupportRelabel.edge D.relabel j) at ha
    change Elimination.Residual.B15SupportRelabel.shell D.relabel (next j) = Elimination.Residual.B15SupportRelabel.edge D.relabel j at hb
    simpa only [outerFace,shell,owner,ha,hb,Finset.insert_comm] using h

theorem inner_members (j : Fin 9) :
    D.shell j∈(D.innerFace j).val ∧ D.shell (next j)∈(D.innerFace j).val := by
  let k := DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv C D.shell_count (Elimination.Residual.B15SupportRelabel.edge D.relabel j)
  obtain ⟨_,_,ha,hb,_,_,_,_⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners
    C.prepared.normalizedCover (C.actualBoundary.insideFace k) (C.actualBoundary.inside_edge k)
  rw [← DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv_rotate] at hb
  simp only [shell_rotate] at hb
  rcases Elimination.Residual.B15SupportRelabel.shell_edge D.relabel j with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · change Elimination.Residual.B15SupportRelabel.shell D.relabel (next j) = next (Elimination.Residual.B15SupportRelabel.edge D.relabel j) at h1
    constructor
    · simpa only [shell,DiskCovering.N27.Lower.Classification.BoundaryLabels.center_shell,innerFace,k,h0] using ha
    · simpa only [shell,DiskCovering.N27.Lower.Classification.BoundaryLabels.center_shell,innerFace,k,h1] using hb
  · change Elimination.Residual.B15SupportRelabel.shell D.relabel j = next (Elimination.Residual.B15SupportRelabel.edge D.relabel j) at h0
    change Elimination.Residual.B15SupportRelabel.shell D.relabel (next j) = Elimination.Residual.B15SupportRelabel.edge D.relabel j at h1
    constructor
    · simpa only [shell,DiskCovering.N27.Lower.Classification.BoundaryLabels.center_shell,innerFace,k,h0] using hb
    · simpa only [shell,DiskCovering.N27.Lower.Classification.BoundaryLabels.center_shell,innerFace,k,h1] using ha

theorem inner_subset (j : Fin 9) : (D.innerFace j).val⊆C.block :=
  C.actualBoundary.inside_subset _

theorem next_prev (_D : ActualNineShellDiagram C) (j : Fin 9) : next (prev j)=j := by
  have h : ∀ j : Fin 9, next (prev j)=j := by native_decide
  exact h j

theorem next_ne (_D : ActualNineShellDiagram C) (j : Fin 9) : j≠next j := by
  have h : ∀ j : Fin 9, j≠next j := by native_decide
  exact h j

theorem support_left_adj (j : Fin 9) :
    VoronoiAdjacent C.centers (D.owner (Elimination.Residual.B15SupportTargets.support D.word j)) (D.shell j) := by
  apply C.face_adjacency (D.outerFace j)
  · rw [D.outer_labels]; simp
  · rw [D.outer_labels]; simp
  · exact D.owner_ne_shell _ _

theorem support_right_adj (j : Fin 9) :
    VoronoiAdjacent C.centers (D.owner (Elimination.Residual.B15SupportTargets.support D.word j)) (D.shell (next j)) := by
  apply C.face_adjacency (D.outerFace j)
  · rw [D.outer_labels]; simp
  · rw [D.outer_labels]; simp
  · exact D.owner_ne_shell _ _

def vertex (deep : Fin 3 → Fin C.siteCount) (v : Fin 27) : Fin C.siteCount :=
  if h : v.val<15 then D.owner ⟨v.val,h⟩ else
  if h' : v.val<24 then D.shell ⟨v.val-15,by omega⟩
  else deep ⟨v.val-24,by omega⟩

@[simp] theorem vertex_owner (deep : Fin 3 → Fin C.siteCount) (i : Fin 15) :
    D.vertex deep (DiskCovering.N27.Lower.B15.Classification.B15SourceRealization.ownerLabel i)=D.owner i := by
  simp [vertex,DiskCovering.N27.Lower.B15.Classification.B15SourceRealization.ownerLabel,i.isLt]

@[simp] theorem vertex_shell (deep : Fin 3 → Fin C.siteCount) (j : Fin 9) :
    D.vertex deep (DiskCovering.N27.Lower.B15.Classification.B15SourceRealization.shellLabel j)=D.shell j := by
  have h0 : ¬15+j.val<15 := by omega
  have h1 : 15+j.val<24 := by omega
  simp [vertex,DiskCovering.N27.Lower.B15.Classification.B15SourceRealization.shellLabel,h0,h1]

@[simp] theorem vertex_deep (deep : Fin 3 → Fin C.siteCount) (j : Fin 3) :
    D.vertex deep (DiskCovering.N27.Lower.B15.Classification.B15SourceRealization.deepLabel j)=deep j := by
  have h0 : ¬24+j.val<15 := by omega
  have h1 : ¬24+j.val<24 := by omega
  simp [vertex,DiskCovering.N27.Lower.B15.Classification.B15SourceRealization.deepLabel,h0,h1]

theorem support_realized (deep : Fin 3 → Fin C.siteCount) :
    FacesRealized C (D.vertex deep) (DiskCovering.N27.Lower.B15.Classification.B15SourceFaces.support D.word) := by
  rintro F hF
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hF
  apply face_of_actual C (D.vertex deep) _ (D.outerFace j)
  intro a ha
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with ha | ha | ha
  · have he : a=DiskCovering.N27.Lower.B15.Classification.B15SourceRealization.shellLabel j := Fin.ext ha
    rw [he,D.vertex_shell,D.outer_labels]; simp
  · have he : a=DiskCovering.N27.Lower.B15.Classification.B15SourceRealization.shellLabel (next j) := Fin.ext ha
    rw [he,D.vertex_shell,D.outer_labels]; simp
  · have he : a=DiskCovering.N27.Lower.B15.Classification.B15SourceRealization.ownerLabel (Elimination.Residual.B15SupportTargets.support D.word j) := Fin.ext ha
    rw [he,D.vertex_owner,D.outer_labels]; simp

theorem owner_span_invariant (r : Elimination.Residual.B15SupportRelabel.Data) (i j : Fin 15) :
    DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan (Elimination.Residual.B15SupportRelabel.owner r i) (Elimination.Residual.B15SupportRelabel.owner r j)=
      DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan i j := by
  have h : ∀ rev : Bool, ∀ base i j : Fin 15,
    DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan (Elimination.Residual.B15SupportRelabel.owner ⟨rev,base,false,0⟩ i)
      (Elimination.Residual.B15SupportRelabel.owner ⟨rev,base,false,0⟩ j)=DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan i j := by native_decide
  exact h r.ownerReverse r.ownerBase i j

theorem owner_path_span_three {u v : Fin 15}
    (p : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.centers).Walk (D.owner u) (D.owner v))
    (hp : p.length≤3) : DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan u v≤5 := by
  have endpoint (i : Fin 15) : D.owner i = C.ownerCycle.owner
      (DiskCovering.N27.Lower.Classification.BoundaryLabels.ownerIndex C D.owner_count (Elimination.Residual.B15SupportRelabel.owner D.relabel i)) := by
    rw [owner, DiskCovering.N27.Lower.Classification.BoundaryLabels.center_owner]
  have hB := D.owner_count
  have h := C.owner_three_edge_span (by omega : C.owners.card≤16)
    (p.copy (endpoint u) (endpoint v)) (by simpa only [SimpleGraph.Walk.length_copy] using hp)
  have he : C.ownerCycle.count=15 := D.count
  have hr : DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan (Elimination.Residual.B15SupportRelabel.owner D.relabel u)
      (Elimination.Residual.B15SupportRelabel.owner D.relabel v)≤5 := by
    simpa only [DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan,DiskCovering.N27.Lower.Classification.BoundaryLabels.ownerIndex,Fin.val_cast,
      he,hB] using h
  rwa [owner_span_invariant] at hr

theorem no_shell_chord {a b : Fin 9} (hab : VoronoiAdjacent C.centers (D.shell a) (D.shell b)) :
    next a=b ∨ next b=a := by
  by_contra hh
  have ha : next a≠b := fun h => hh (Or.inl h)
  have hb : next b≠a := fun h => hh (Or.inr h)
  have hab' : a≠b := fun h => hab.1 (congrArg D.shell h)
  have allowed : AllowedChord D.word a b := by
    refine ⟨hab',ha,hb,?_⟩
    intro u hu v hv
    have near (j : Fin 9) (o : Fin 15)
        (ho : o∈({Elimination.Residual.B15SupportTargets.support D.word (prev j),Elimination.Residual.B15SupportTargets.support D.word j} : Finset (Fin 15))) :
        VoronoiAdjacent C.centers (D.owner o) (D.shell j) := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at ho
      rcases ho with rfl | rfl
      · simpa only [D.next_prev] using D.support_right_adj (prev j)
      · exact D.support_left_adj j
    let p : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.centers).Walk (D.owner u) (D.owner v) :=
      .cons (near a u hu) (.cons hab (.cons
        (voronoiDualGraph_symmetric C.centers (near b v hv)) .nil))
    exact D.owner_path_span_three p (Nat.le_refl 3)
  obtain ⟨e,he,hends⟩ := chords_complete D.word a b allowed
  let deep : Fin 3 → Fin C.siteCount := fun _ => C.originLabel
  apply DiskCovering.N27.Lower.B15.Classification.B15SourceRealization.excluded C D.count (chordSource e) D.relabel (D.vertex deep)
  · intro i
    rw [D.vertex_owner]
    exact D.owner_binding i
  · rw [DiskCovering.N27.Lower.B15.Classification.B15SourceFaces.chord_binding,he]
    intro f hf
    rcases Finset.mem_union.mp hf with hs | hx
    · exact D.support_realized deep f hs
    · have hfx : f={15+(chordEnds e).1.val,15+(chordEnds e).2.val} := by simpa using hx
      subst f
      apply face_of_pair C (D.vertex deep)
        (DiskCovering.N27.Lower.B15.Classification.B15SourceRealization.shellLabel (chordEnds e).1)
        (DiskCovering.N27.Lower.B15.Classification.B15SourceRealization.shellLabel (chordEnds e).2)
      rw [D.vertex_shell,D.vertex_shell]
      rcases hends with he | he
      · rw [show (chordEnds e).1 = a from congrArg Prod.fst he,
          show (chordEnds e).2 = b from congrArg Prod.snd he]
        exact Or.inr hab
      · rw [show (chordEnds e).1 = b from congrArg Prod.fst he,
          show (chordEnds e).2 = a from congrArg Prod.snd he]
        exact Or.inr hab.symm

end ActualNineShellDiagram
end
end DiskCovering.N27.Lower.B15.Classification

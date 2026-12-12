module

public import DiskCovering.N27.Lower.B15.Diagram
meta import DiskCovering.N27.Lower.B15.Diagram

@[expose] public section


/-! Every shell edge has an actual inner third site. The chord exclusion
forces that site to be deep. A single enumeration of the actual deep-site
set supplies all nine colors. Pair exclusions then force all three actual
deep labels, so the disk budget removes every attachment. -/
namespace DiskCovering.N27.Lower.B15.Classification
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.N27.Lower.Residual DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.N27.Lower.B15.Classification.B15LayerData DiskCovering.N27.Lower.B15.Classification.B15SourceRealization
open scoped Classical
noncomputable section

namespace ActualNineShellDiagram
variable {R : ℝ} {C : ActualCompetitor R} (D : ActualNineShellDiagram C)

private theorem no_cycle_triangle (j k : Fin 9) (h0 : k≠j) (h1 : k≠next j)
    (he0 : next k=j ∨ next j=k) (he1 : next k=next j ∨ next (next j)=k) : False := by
  have h : ∀ j k : Fin 9, k≠j → k≠next j →
    (next k=j ∨ next j=k) → (next k=next j ∨ next (next j)=k) → False := by
    native_decide
  exact h j k h0 h1 he0 he1

theorem inner_third_deep (j : Fin 9) :
    ∃ v : ↥C.blockDeep, (D.innerFace j).val={D.shell j,D.shell (next j),v.val} := by
  obtain ⟨v,hv,hv0,hv1⟩ := face_exists_third_label (D.innerFace j) (D.shell j) (D.shell (next j))
  have hvB : v∈C.block := D.inner_subset j hv
  have hvdeep : v∈C.blockDeep := by
    refine Finset.mem_sdiff.mpr ⟨hvB,?_⟩
    intro hs
    have hvS : v∈C.interfaceShell := Finset.mem_inter.mpr ⟨hvB,hs⟩
    obtain ⟨k,hk⟩ := D.shell_surjective hvS
    subst v
    have h0 : k≠j := fun h => hv0 (congrArg D.shell h)
    have h1 : k≠next j := fun h => hv1 (congrArg D.shell h)
    have he0 := D.no_shell_chord
      (C.face_adjacency (D.innerFace j) hv (D.inner_members j).1 hv0)
    have he1 := D.no_shell_chord
      (C.face_adjacency (D.innerFace j) hv (D.inner_members j).2 hv1)
    exact no_cycle_triangle j k h0 h1 he0 he1
  refine ⟨⟨v,hvdeep⟩,?_⟩
  exact (D.innerFace j).eq_three_members
    (fun h => D.next_ne j (D.shell_injective h)) hv0.symm hv1.symm
    (D.inner_members j).1 (D.inner_members j).2 hv

def deepAt (j : Fin 9) : ↥C.blockDeep := Classical.choose (D.inner_third_deep j)

theorem inner_labels (j : Fin 9) :
    (D.innerFace j).val={D.shell j,D.shell (next j),(D.deepAt j).val} :=
  Classical.choose_spec (D.inner_third_deep j)

theorem deep_le_three (D : ActualNineShellDiagram C) : C.blockDeep.card≤3 := by
  have h := C.actual_four_part_budget
  have hB := D.owner_count
  have hk := D.shell_count
  omega

def palette (v : ↥C.blockDeep) : Fin 3 :=
  ⟨(C.blockDeep.equivFin v).val,lt_of_lt_of_le (C.blockDeep.equivFin v).isLt D.deep_le_three⟩

theorem palette_injective : Function.Injective D.palette := by
  intro a b hab
  apply C.blockDeep.equivFin.injective
  apply Fin.ext
  exact congrArg (fun i : Fin 3 => i.val) hab

def color (j : Fin 9) : Fin 3 := D.palette (D.deepAt j)

def deepForPalette (_D : ActualNineShellDiagram C) (i : Fin 3) : Fin C.siteCount :=
  if h : i.val<C.blockDeep.card then
    (C.blockDeep.equivFin.symm ⟨i.val,h⟩).val else C.originLabel

theorem deepForPalette_palette (v : ↥C.blockDeep) :
    D.deepForPalette (D.palette v)=v.val := by
  simp [deepForPalette,palette,(C.blockDeep.equivFin v).isLt]

theorem inner_realized (deep : Fin 3 → Fin C.siteCount) (j : Fin 9) (d : Fin 3)
    (hd : deep d=(D.deepAt j).val) :
    FaceRealized C (D.vertex deep) {15+j.val,15+(next j).val,24+d.val} := by
  apply face_of_actual C (D.vertex deep) _ (D.innerFace j)
  intro a ha
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with ha | ha | ha
  · have he : a=DiskCovering.N27.Lower.B15.Classification.B15SourceRealization.shellLabel j := Fin.ext ha
    rw [he,D.vertex_shell,D.inner_labels]; simp
  · have he : a=DiskCovering.N27.Lower.B15.Classification.B15SourceRealization.shellLabel (next j) := Fin.ext ha
    rw [he,D.vertex_shell,D.inner_labels]; simp
  · have he : a=DiskCovering.N27.Lower.B15.Classification.B15SourceRealization.deepLabel d := Fin.ext ha
    rw [he,D.vertex_deep,hd,D.inner_labels]; simp

theorem pair_forbidden (e : Fin 178) (he : pairWord e=D.word) :
    D.color (pairEnds e).1≠D.color (pairEnds e).2 := by
  intro hcolor
  have hsame : D.deepAt (pairEnds e).1=D.deepAt (pairEnds e).2 := D.palette_injective hcolor
  let deep : Fin 3 → Fin C.siteCount := fun _ => (D.deepAt (pairEnds e).1).val
  apply DiskCovering.N27.Lower.B15.Classification.B15SourceRealization.excluded C D.count (pairSource e) D.relabel (D.vertex deep)
  · intro j
    rw [D.vertex_owner]
    exact D.owner_binding j
  · rw [DiskCovering.N27.Lower.B15.Classification.B15SourceFaces.pair_binding,he]
    intro f hf
    rcases Finset.mem_union.mp hf with hs | hi
    · exact D.support_realized deep f hs
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact D.inner_realized deep (pairEnds e).1 0 rfl
      · exact D.inner_realized deep (pairEnds e).2 0 (congrArg Subtype.val hsame)

theorem proper_colors : ProperColors D.word D.color := D.pair_forbidden

theorem deep_card (D : ActualNineShellDiagram C) : C.blockDeep.card=3 := by
  have hc := proper_colors_surjective D.word D.color D.proper_colors
  have hp : Function.Surjective D.palette := by
    intro i
    obtain ⟨j,hj⟩ := hc i
    exact ⟨D.deepAt j,hj⟩
  have hcard := Fintype.card_le_of_surjective D.palette hp
  have hlo : 3≤C.blockDeep.card := by simpa using hcard
  exact Nat.le_antisymm D.deep_le_three hlo

theorem outside_empty (D : ActualNineShellDiagram C) : C.outsideBlock=∅ := by
  have h := C.actual_four_part_budget
  have hB := D.owner_count
  have hk := D.shell_count
  have hd := D.deep_card
  exact Finset.card_eq_zero.mp (by omega)

theorem deepForPalette_mem (i : Fin 3) : D.deepForPalette i∈C.blockDeep := by
  have hi : i.val<C.blockDeep.card := by rw [D.deep_card]; exact i.isLt
  simp only [deepForPalette,dite_eq_left hi]
  exact (C.blockDeep.equivFin.symm ⟨i.val,hi⟩).property

theorem palette_deepForPalette (i : Fin 3) :
    D.palette ⟨D.deepForPalette i,D.deepForPalette_mem i⟩=i := by
  have hi : i.val<C.blockDeep.card := by rw [D.deep_card]; exact i.isLt
  have he : (⟨D.deepForPalette i,D.deepForPalette_mem i⟩ : ↥C.blockDeep)=
      C.blockDeep.equivFin.symm ⟨i.val,hi⟩ := by
    apply Subtype.ext
    simp only [deepForPalette,dite_eq_left hi]
  rw [he]
  apply Fin.ext
  simp [palette]

theorem deepForPalette_injective : Function.Injective D.deepForPalette := by
  intro i j hij
  have hsub : (⟨D.deepForPalette i,D.deepForPalette_mem i⟩ : ↥C.blockDeep)=
      ⟨D.deepForPalette j,D.deepForPalette_mem j⟩ := Subtype.ext hij
  have h := congrArg D.palette hsub
  simpa only [D.palette_deepForPalette] using h

end ActualNineShellDiagram

structure ColoredNineShellDiagram {R : ℝ} (C : ActualCompetitor R) where
  base : ActualNineShellDiagram C
  state : Fin 20
  permutation : Fin 6
  word_binding : stateWord state=base.word
  color_binding : base.color=fun j => colorPerm permutation (colors state j)

namespace ActualNineShellDiagram
variable {R : ℝ} {C : ActualCompetitor R} (D : ActualNineShellDiagram C)

theorem exists_colored : ∃ E : ColoredNineShellDiagram C, E.base=D := by
  obtain ⟨s,p,hw,hc⟩ := colors_complete D.word D.color D.proper_colors
  exact ⟨⟨D,s,p,hw,hc⟩,rfl⟩

end ActualNineShellDiagram

namespace ColoredNineShellDiagram
variable {R : ℝ} {C : ActualCompetitor R} (E : ColoredNineShellDiagram C)

def deep (j : Fin 3) : Fin C.siteCount := E.base.deepForPalette (colorPerm E.permutation j)
def vertex : Fin 27 → Fin C.siteCount := E.base.vertex E.deep

theorem deep_mem (j : Fin 3) : E.deep j∈C.blockDeep := E.base.deepForPalette_mem _

theorem deep_injective : Function.Injective E.deep :=
  E.base.deepForPalette_injective.comp (colorPerm_bijective E.permutation).1

theorem deepAt_binding (j : Fin 9) : E.deep (colors E.state j)=(E.base.deepAt j).val := by
  have hc := congrFun E.color_binding j
  change E.base.palette (E.base.deepAt j)=colorPerm E.permutation (colors E.state j) at hc
  simp only [deep,← hc,E.base.deepForPalette_palette]

theorem inner_labels (j : Fin 9) :
    (E.base.innerFace j).val={E.base.shell j,E.base.shell (next j),E.deep (colors E.state j)} := by
  rw [E.deepAt_binding]
  exact E.base.inner_labels j

theorem inner_realized : FacesRealized C E.vertex (DiskCovering.N27.Lower.B15.Classification.B15SourceFaces.inner (colors E.state)) := by
  rintro f hf
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
  exact E.base.inner_realized E.deep j (colors E.state j) (E.deepAt_binding j)

theorem support_realized :
    FacesRealized C E.vertex (DiskCovering.N27.Lower.B15.Classification.B15SourceFaces.support (stateWord E.state)) := by
  rw [E.word_binding]
  exact E.base.support_realized E.deep



end ColoredNineShellDiagram
end
end DiskCovering.N27.Lower.B15.Classification

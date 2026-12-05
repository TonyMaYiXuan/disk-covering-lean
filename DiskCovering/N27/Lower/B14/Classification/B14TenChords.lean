module

public import DiskCovering.N27.Lower.B14.Classification.B14TenDiagram
public import DiskCovering.N27.Lower.Classification.CliqueFaces

@[expose] public section

/-! A surviving shell chord is a genuine triangular ear. The other face
of its actual edge belongs to the original block and has a deep third
site. Every other edge of the reduced boundary keeps its original inner
face. Thus no planar drawing or guessed order is an input to the colors. -/
namespace DiskCovering.N27.Classification.ChordedTenShellDiagram
open Residual UnitDiskVoronoi ActualFaceGeometry CentralBarrier
open B14TenLayerData BoundarySourceRealization
open scoped Classical
noncomputable section
variable {R : ℝ} {C : ActualCompetitor R} (E : ChordedTenShellDiagram C)

theorem remaining_adj (i : Fin 4) (hi : caseFlags E.state i=true) :
    VoronoiAdjacent C.centers (E.base.shell (remainingEnds i).1)
      (E.base.shell (remainingEnds i).2) := by
  rw [← E.flags_binding] at hi
  exact (of_decide_eq_true hi).2

theorem adjacency_of_edge {a b : Fin 10} (h : Edge E.state a b) :
    VoronoiAdjacent C.centers (E.base.shell a) (E.base.shell b) := by
  rcases h.2 with hnext | hnext | ⟨i,hi,hends⟩
  · simpa only [B14TenRelabel.rotate_shell,hnext] using E.base.boundary.shell_adj a
  · have ha : VoronoiAdjacent C.centers (E.base.shell b) (E.base.shell a) := by
      simpa only [B14TenRelabel.rotate_shell,hnext] using E.base.boundary.shell_adj b
    exact voronoiDualGraph_symmetric C.centers ha
  · have hadj := E.remaining_adj i hi
    rcases hends with hends | hends
    · simpa only [hends] using hadj
    · rw [hends] at hadj
      exact voronoiDualGraph_symmetric C.centers hadj

theorem edge_of_adjacency {a b : Fin 10}
    (h : VoronoiAdjacent C.centers (E.base.shell a) (E.base.shell b)) : Edge E.state a b := by
  refine ⟨(fun hh => h.1 (congrArg E.base.shell hh)),?_⟩
  by_cases hn : next a=b ∨ next b=a
  · rcases hn with ha | hb
    · exact Or.inl ha
    · exact Or.inr (Or.inl hb)
  · obtain ⟨i,hw,hends⟩ := E.base.shell_chord_remaining h hn
    have hi : E.base.actualFlags i=true := by
      change decide (remainingWord i=E.base.word ∧
        VoronoiAdjacent C.centers (E.base.shell (remainingEnds i).1)
          (E.base.shell (remainingEnds i).2))=true
      rw [decide_eq_true_eq]
      refine ⟨hw,?_⟩
      rcases hends with he | he
      · simpa only [he] using h
      · rw [he]
        exact voronoiDualGraph_symmetric C.centers h
    rw [E.flags_binding] at hi
    exact Or.inr (Or.inr ⟨i,hi,hends⟩)

theorem base_realized (deep : Fin 3 → Fin C.siteCount) :
    FacesRealized C (E.base.vertex deep) (baseFaces E.state) := by
  intro f hf
  rcases Finset.mem_union.mp hf with hs | hc
  · rw [E.word_binding] at hs
    exact E.base.support_realized deep f hs
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hc
    exact E.base.chord_realized deep _ (E.remaining_adj i (Finset.mem_filter.mp hi).2)

theorem shell_mem_block (j : Fin 10) : E.base.shell j∈C.block :=
  (Finset.mem_inter.mp (E.base.boundary.shell_mem j)).1

theorem deep_face_exists (j : Fin 10) (hj : j.val < innerSize E.state) :
    ∃ f : C.Face,∃ v : ↥C.blockDeep,
      f.val={E.base.shell (innerA E.state j),E.base.shell (innerB E.state j),v.val} := by
  let a := innerA E.state j
  let b := innerB E.state j
  obtain ⟨hne,hedge,hoptions⟩ := inner_edge_options E.state j hj
  have hab : E.base.shell a≠E.base.shell b :=
    fun h => hne (E.base.boundary.shell_injective h)
  rcases hoptions with ⟨hnext,hno⟩ | ⟨hnext,hn0,hn1,honly⟩
  · change next a = b at hnext
    let f := E.base.innerFace a
    have hm : E.base.shell a∈f.val ∧ E.base.shell b∈f.val := by
      simpa only [f,B14TenRelabel.rotate_shell,hnext] using E.base.boundary.inner_members a
    obtain ⟨v,hv,hva,hvb⟩ := face_exists_third_label f (E.base.shell a) (E.base.shell b)
    have hvB : v∈C.block := E.base.boundary.inner_subset a hv
    have hvD : v∈C.blockDeep := by
      refine Finset.mem_sdiff.mpr ⟨hvB,?_⟩
      intro hvS
      obtain ⟨t,ht⟩ := E.base.boundary.shell_surjective (Finset.mem_inter.mpr ⟨hvB,hvS⟩)
      subst v
      apply hno t
      · exact fun h => hva (congrArg E.base.shell h)
      · exact fun h => hvb (congrArg E.base.shell h)
      · exact E.edge_of_adjacency (C.face_adjacency f hm.1 hv hva.symm)
      · exact E.edge_of_adjacency (C.face_adjacency f hm.2 hv hvb.symm)
    exact ⟨f,⟨v,hvD⟩,f.eq_three_members hab hva.symm hvb.symm hm.1 hm.2 hv⟩
  · change next (next a) = b at hnext
    have hleft : VoronoiAdjacent C.centers (E.base.shell a) (E.base.shell (next a)) := by
      simpa only [B14TenRelabel.rotate_shell] using E.base.boundary.shell_adj a
    have hright : VoronoiAdjacent C.centers (E.base.shell (next a)) (E.base.shell b) := by
      simpa only [B14TenRelabel.rotate_shell,hnext] using E.base.boundary.shell_adj (next a)
    obtain ⟨ear,hear⟩ := C.clique_has_actual_face hleft hright
      (voronoiDualGraph_symmetric C.centers (E.adjacency_of_edge hedge))
    have hearB : ear.val⊆C.block := by
      intro v hv
      rw [hear] at hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> exact E.shell_mem_block _
    have hnot : ¬(finRotate 10 a=b ∨ finRotate 10 b=a) := by
      simpa only [B14TenRelabel.rotate_shell,not_or] using And.intro hn0 hn1
    obtain ⟨f,hfne,hfB,hfa,hfb⟩ := E.base.boundary.chord_other_block_face hne hnot ear hearB
      (by change E.base.shell a ∈ ear.val; rw [hear]; simp)
      (by change E.base.shell b ∈ ear.val; rw [hear]; simp)
    obtain ⟨v,hv,hva,hvb⟩ := face_exists_third_label f (E.base.shell a) (E.base.shell b)
    have hvB : v∈C.block := hfB hv
    have hf : f.val={E.base.shell a,E.base.shell b,v} :=
      f.eq_three_members hab hva.symm hvb.symm hfa hfb hv
    have hvD : v∈C.blockDeep := by
      refine Finset.mem_sdiff.mpr ⟨hvB,?_⟩
      intro hvS
      obtain ⟨t,ht⟩ := E.base.boundary.shell_surjective (Finset.mem_inter.mpr ⟨hvB,hvS⟩)
      subst v
      have ht : t=next a := honly t
        (fun h => hva (congrArg E.base.shell h))
        (fun h => hvb (congrArg E.base.shell h))
        (E.edge_of_adjacency (C.face_adjacency f hfa hv hva.symm))
        (E.edge_of_adjacency (C.face_adjacency f hfb hv hvb.symm))
      apply hfne
      apply Subtype.ext
      rw [hf,hear,ht]
      ext z
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto
    exact ⟨f,⟨v,hvD⟩,hf⟩

def centralFace (j : Fin 10) (hj : j.val < innerSize E.state) : C.Face :=
  (E.deep_face_exists j hj).choose

def deepAt (j : Fin 10) : ↥C.blockDeep :=
  if h : j.val < innerSize E.state then (E.deep_face_exists j h).choose_spec.choose
  else ⟨C.originLabel,C.originLabel_mem_blockDeep⟩

theorem central_labels (j : Fin 10) (hj : j.val < innerSize E.state) :
    (E.centralFace j hj).val=
      {E.base.shell (innerA E.state j),E.base.shell (innerB E.state j),(E.deepAt j).val} := by
  simpa only [centralFace,deepAt,dite_eq_left hj] using (E.deep_face_exists j hj).choose_spec.choose_spec

end
end DiskCovering.N27.Classification.ChordedTenShellDiagram

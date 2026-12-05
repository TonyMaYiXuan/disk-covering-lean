module

public import DiskCovering.N27.Lower.Classification.ActualBoundaryDiagram
public import DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
public import DiskCovering.N27.Lower.Classification.CliqueFaces
public import DiskCovering.N27.Lower.Classification.BlockComplex

@[expose] public section

/-! Actual shell chords have two genuine block faces. This uses the
complete F₂ rim already proved for the original block, with no assumption
on attachments outside it. It is the local operation needed to remove a
triangular shell ear while keeping the second physical face and witness. -/
namespace DiskCovering.N27.Classification.ActualBoundaryDiagram
open UnitDiskVoronoi CentralPatchIncidence
open scoped Classical
noncomputable section
variable {R : ℝ} {b k : ℕ} {C : ActualCompetitor R} {u : Fin k → Fin b}
variable (D : ActualBoundaryDiagram C u)

theorem rim_implies_next {a c : Fin k} (hne : a≠c)
    (h : (D.shell a,D.shell c)∈CentralPatchBoundary.rim C.centers C.block ∨
      (D.shell c,D.shell a)∈CentralPatchBoundary.rim C.centers C.block) :
    finRotate k a=c ∨ finRotate k c=a := by
  obtain ⟨index,hi⟩ := (C.actualBoundary.rim_pair_iff_cycle (D.shell a) (D.shell c)).mp h
  let e := BoundaryLabels.shellEquiv C D.shell_count
  let j : Fin k := D.relabel.edge.symm (e.symm index)
  have hj : BoundaryLabels.shellEquiv C D.shell_count (D.relabel.edge j)=index := by
    dsimp only [j,e]
    simp only [Equiv.apply_symm_apply]
  have hp : ({D.shell j,D.shell (finRotate k j)} : Finset (Fin C.siteCount))=
      {C.actualBoundary.vertex index,
        C.actualBoundary.vertex (finRotate C.actualBoundary.size index)} := by
    rcases D.relabel.shell_edge j with ⟨h0,h1⟩ | ⟨h0,h1⟩
    · simp only [shell,BoundaryLabels.center_shell,h0,h1,
        BoundaryLabels.shellEquiv_rotate,hj]
    · simp only [shell,BoundaryLabels.center_shell,h0,h1,
        BoundaryLabels.shellEquiv_rotate,hj,Finset.pair_comm]
  have he : ({D.shell a,D.shell c} : Finset (Fin C.siteCount))=
      {D.shell j,D.shell (finRotate k j)} := by
    rw [hp]
    rcases hi with ⟨ha,hc⟩|⟨hc,ha⟩
    · rw [ha,hc]
    · rw [ha,hc,Finset.pair_comm]
  have ha : a=j ∨ a=finRotate k j := by
    have hm : D.shell a∈({D.shell j,D.shell (finRotate k j)} : Finset (Fin C.siteCount)) := by
      rw [← he]; simp
    simpa only [Finset.mem_insert,Finset.mem_singleton,D.shell_injective.eq_iff] using hm
  have hc : c=j ∨ c=finRotate k j := by
    have hm : D.shell c∈({D.shell j,D.shell (finRotate k j)} : Finset (Fin C.siteCount)) := by
      rw [← he]; simp
    simpa only [Finset.mem_insert,Finset.mem_singleton,D.shell_injective.eq_iff] using hm
  rcases ha with rfl|rfl <;> rcases hc with rfl|rfl
  · exact False.elim (hne rfl)
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact False.elim (hne rfl)

theorem chord_other_block_face {a c : Fin k} (hne : a≠c)
    (hchord : ¬(finRotate k a=c ∨ finRotate k c=a))
    (f : C.Face) (hf : f.val⊆C.block) (ha : D.shell a∈f.val) (hc : D.shell c∈f.val) :
    ∃ g : C.Face,g≠f ∧ g.val⊆C.block ∧ D.shell a∈g.val ∧ D.shell c∈g.val := by
  let S := pairFaces C.centers C.block (D.shell a) (D.shell c)
  have hfm : f∈S := mem_pairFaces.mpr ⟨hf,ha,hc⟩
  have hab : D.shell a≠D.shell c := fun h => hne (D.shell_injective h)
  have hnot : ¬((D.shell a,D.shell c)∈CentralPatchBoundary.rim C.centers C.block ∨
      (D.shell c,D.shell a)∈CentralPatchBoundary.rim C.centers C.block) :=
    fun h => hchord (D.rim_implies_next hne h)
  have hcard : S.card=2 := by
    dsimp only [S]
    rw [pair_card C.prepared.normalizedCover hab ⟨f,hfm⟩,ite_eq_right hnot]
  have hpos : 0<(S.erase f).card := by
    rw [Finset.card_erase_of_mem hfm,hcard]
    norm_num
  obtain ⟨g,hg⟩ := Finset.card_pos.mp hpos
  exact ⟨g,(Finset.mem_erase.mp hg).1,mem_pairFaces.mp (Finset.mem_erase.mp hg).2⟩

/-- A noncyclic shell chord cannot have any actual common owner neighbour.
Its two block faces already exhaust the pair's two possible actual faces. -/
theorem chord_no_common_owner {a c : Fin k}
    (hchord : ¬(finRotate k a=c ∨ finRotate k c=a))
    (hac : VoronoiAdjacent C.centers (D.shell a) (D.shell c)) (o : Fin b)
    (hoa : VoronoiAdjacent C.centers (D.owner o) (D.shell a))
    (hoc : VoronoiAdjacent C.centers (D.owner o) (D.shell c)) : False := by
  have hne : a≠c := fun h => hac.1 (congrArg D.shell h)
  obtain ⟨f,hf,ha,hc⟩ := C.blockEdge_has_blockFace
    (Finset.mem_inter.mp (D.shell_mem a)).1
    (Finset.mem_inter.mp (D.shell_mem c)).1 hac
  have hfB := (C.mem_blockFaces f).mp hf
  obtain ⟨g,hgf,hgB,hga,hgc⟩ := D.chord_other_block_face hne hchord f hfB ha hc
  obtain ⟨h,hh⟩ := C.clique_has_actual_face hoa hac
    (voronoiDualGraph_symmetric C.centers hoc)
  have hoB : D.owner o∉C.block := by
    intro ho
    exact TwoLayerBoundaryCount.mem_interiorSites.mp (C.block_subset_nonowners ho) (D.owner_mem o)
  have hhf : h≠f := by
    intro he
    have hm : D.owner o∈h.val := by rw [hh];simp
    rw [he] at hm
    exact hoB (hfB hm)
  have hhg : h≠g := by
    intro he
    have hm : D.owner o∈h.val := by rw [hh];simp
    rw [he] at hm
    exact hoB (hgB hm)
  have hsub : ({f,g,h} : Finset C.Face)⊆
      pairFaces C.centers Finset.univ (D.shell a) (D.shell c) := by
    intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact mem_pairFaces.mpr ⟨Finset.subset_univ _,ha,hc⟩
    · exact mem_pairFaces.mpr ⟨Finset.subset_univ _,hga,hgc⟩
    · exact mem_pairFaces.mpr ⟨Finset.subset_univ _,by rw [hh];simp,by rw [hh];simp⟩
  have hthree : ({f,g,h} : Finset C.Face).card=3 := by
    simp [hgf.symm,hhf.symm,hhg.symm]
  have hle := (Finset.card_le_card hsub).trans
    (pair_card_le_two C.prepared.normalizedCover Finset.univ hac.1)
  rw [hthree] at hle
  omega


end
end DiskCovering.N27.Classification.ActualBoundaryDiagram

module

public import DiskCovering.N25.Lower.B15.K9.Core.Model

@[expose] public section

/-! Incidence filters for completion of a partially specified central graph.
Every discarded branch violates an original edge count, even if all the
remaining optional edges are inserted. The hub and the rim use different
original incidence numbers. -/

namespace DiskCovering.N25.Lower.B15.K9.Core.NineCore

theorem edges_mono {L M : Finset Edge} (h : L ⊆ M) (N : Finset Nat) :
    edges L N ⊆ edges M N := by
  intro e he
  rcases Finset.mem_union.mp he with hr | hn
  · rcases Finset.mem_union.mp hr with hr | hl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hr)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (h hl))
  · exact Finset.mem_union_right _ hn

theorem common_mono {L M : Finset Edge} (h : L ⊆ M) (N : Finset Nat) (a b : Vertex) :
    commonNeighbors L N a b ⊆ commonNeighbors M N a b := by
  intro v hv
  obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,edges_mono h N ha,edges_mono h N hb⟩

def inside (N : Finset Nat) : Finset Edge :=
  chordPool.filter fun e => e.1 ∈ N ∧ e.2 ∈ N

def fixedSpoke (N : Finset Nat) (L H : Finset Edge) : Bool :=
  N.checkAll fun i =>
    if hi : i < 9 then
      let a : Vertex := ⟨i, by omega⟩
      decide ((commonNeighbors L N a 9).card ≤ 2 ∧
        2 ≤ (commonNeighbors H N a 9).card)
    else false

theorem fixedSpoke_of_completion {L M H : Finset Edge} {N : Finset Nat}
    (hL : L ⊆ M) (hH : M ⊆ H) (hN : N ⊆ Finset.range 9)
    (hg : GraphIncidences M N) : fixedSpoke N L H = true := by
  apply (Finset.checkAll_eq_true _ _).mpr
  intro i hi
  have hit := Finset.mem_range.mp (hN hi)
  let a : Vertex := ⟨i, by omega⟩
  have he : Adj M N a 9 := by
    change sortedEdge i 9 ∈ edges M N
    rw [show sortedEdge i 9 = (i,9) by simp [sortedEdge, Nat.le_of_lt hit]]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
  have hr : ¬ rimEdge a 9 := by simp [rimEdge]
  have hc := hg a 9 he
  rw [ite_eq_right hr] at hc
  have hl := Finset.card_le_card (common_mono hL N a 9)
  have hh := Finset.card_le_card (common_mono hH N a 9)
  dsimp only [a] at hc hl hh
  simp only [dite_eq_left hit,decide_eq_true_eq]
  exact ⟨by omega,by omega⟩

def possibleRim (N : Finset Nat) (L : Finset Edge) : Bool :=
  (List.finRange 9).all fun i =>
    decide ((commonNeighbors L N (shellVertex i) (shellVertex (i+1))).card ≤ 1)

theorem possibleRim_of_completion {L M : Finset Edge} (h : L ⊆ M) {N : Finset Nat}
    (hg : GraphIncidences M N) : possibleRim N L = true := by
  apply List.all_eq_true.mpr
  intro i _
  have every : ∀ j : Shell, rimEdge (shellVertex j) (shellVertex (j+1)) := by decide +kernel
  have hr := every i
  have he : Adj M N (shellVertex i) (shellVertex (i+1)) :=
    Finset.mem_union_left _ (Finset.mem_union_left _ ((rimEdge_iff _ _).mpr hr))
  have hc := hg _ _ he
  rw [ite_eq_left hr] at hc
  exact decide_eq_true (le_trans (Finset.card_le_card (common_mono h N _ _)) hc.le)

def candidates (N : Finset Nat) (L : Finset Edge) : Finset Edge :=
  (chordPool \ inside N).filter fun e => possibleRim N (insert e L) = true

/-- One certificate per normalized hub set. The terminal callback identifies
the exact labeled chord set and its canonical face table. -/
def checkHub (N : Finset Nat) (accept : Finset Edge → Bool) : Bool :=
  let count := 9 - N.card
  (Finset.range (count+1)).checkAll fun k =>
    ((inside N).powersetCard k).checkAll fun L =>
      if fixedSpoke N L (L ∪ (chordPool \ inside N)) then
        ((candidates N L).powersetCard (count-k)).checkAll fun S =>
          let M := L ∪ S
          if ShellDegree M ∧ GraphIncidences M N then accept M else true
      else true

theorem checkHub_sound {M : Finset Edge} {N : Finset Nat} {accept : Finset Edge → Bool}
    (hc : checkHub N accept = true) (hm : M ⊆ chordPool) (hn : N ⊆ Finset.range 9)
    (ht : M.card + N.card = 9) (hd : ShellDegree M) (hg : GraphIncidences M N) :
    accept M = true := by
  let L := M ∩ inside N
  let S := M \ inside N
  have hL : L ⊆ M := Finset.inter_subset_left
  have hLi : L ⊆ inside N := Finset.inter_subset_right
  have hS : S ⊆ M := Finset.sdiff_subset
  have hX : S ⊆ chordPool \ inside N := by
    intro e he
    exact Finset.mem_sdiff.mpr ⟨hm (hS he),(Finset.mem_sdiff.mp he).2⟩
  have hU : L ∪ S = M := by
    ext e
    simp [L, S]
  have hdis : Disjoint L S := by
    apply Finset.disjoint_left.mpr
    intro e he hs
    exact (Finset.mem_sdiff.mp hs).2 (hLi he)
  have hcard : L.card + S.card = M.card := by
    rw [← Finset.card_union_of_disjoint hdis,hU]
  have hH : M ⊆ L ∪ (chordPool \ inside N) := by
    intro e he
    rw [← hU] at he
    rcases Finset.mem_union.mp he with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (hX h)
  have hgood := fixedSpoke_of_completion hL hH hn hg
  have hCand : S ⊆ candidates N L := by
    intro e he
    apply Finset.mem_filter.mpr
    refine ⟨hX he,possibleRim_of_completion ?_ hg⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | h
    · exact hS he
    · exact hL h
  have hk := (Finset.checkAll_eq_true _ _).mp hc L.card (Finset.mem_range.mpr (by omega))
  have hline := (Finset.checkAll_eq_true _ _).mp hk L (Finset.mem_powersetCard.mpr ⟨hLi,rfl⟩)
  simp only [hgood,ite_true] at hline
  have he := (Finset.checkAll_eq_true _ _).mp hline S
    (Finset.mem_powersetCard.mpr ⟨hCand,by omega⟩)
  simpa only [hU,ite_eq_left (And.intro hd hg)] using he

end DiskCovering.N25.Lower.B15.K9.Core.NineCore

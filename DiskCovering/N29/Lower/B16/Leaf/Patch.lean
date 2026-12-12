module

public import DiskCovering.N29.Lower.B16.ChordExit
public import DiskCovering.N29.Lower.B16.K9

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch cyclicEdges diskEdges onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin 9→Fin n}

/-- Reconstruct a patch carrying the actual signed nine-cycle and its
injective supporter assignment. The interior faces come from the same
original edge counts used for Stokes, including possible weak ties. -/
def patch (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9)
    (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (inc : B18.Classification.Eighteen.Marked.RingIncidence D.labels.1 Q v) : ShellPatch (positiveOwners d) Q D.labels.1 := by
  have qv (i : Fin 9) : v i∈Q := (Finset.mem_filter.mp (L.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ i))).1
  have inner (i : Fin 9) : ∃ f∈onBlock D.labels.1 Q,v i∈f ∧ v (finRotate 9 i)∈f := by
    let e : Finset (Fin n) := {v i,v (finRotate 9 i)}
    have ne : v i≠v (finRotate 9 i) := L.1.ne ((Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by decide : 2≤9) i).symm)
    have edge : e∈diskEdges D.labels.1 :=
      mem_neighbors.mp (adjacent_of_face (L.2.2.2 i) ne (by simp) (by simp))
    have ori := inc e (Finset.mem_filter.mpr ⟨edge,by simp [e,Finset.insert_subset_iff,qv]⟩)
    have rim : e∈cyclicEdges v := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [ite_eq_left rim] at ori
    obtain ⟨f,hf⟩ := Finset.card_pos.mp (show 0<((onBlock D.labels.1 Q).filter (fun f => e⊆f)).card by omega)
    obtain ⟨inQ,sub⟩ := Finset.mem_filter.mp hf
    exact ⟨f,inQ,sub (by simp [e]),sub (by simp [e])⟩
  exact ⟨9,by decide,⟨v,L.1⟩,L.2.1,fun i => Classical.choose (inner i),
    fun i => (Classical.choose_spec (inner i)).1,fun i => (Classical.choose_spec (inner i)).2,
    o,L.2.2.1,L.2.2.2,inc,hs ▸ P.face_count,hs ▸ P.edge_count⟩

end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf

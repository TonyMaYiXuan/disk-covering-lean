module

public import DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral

@[expose] public section

/-! Splitting an oriented face complex into two actual face families.
When the directed edge sets are disjoint and every exposed edge of the
first family has its reverse in the second, the second boundary is the
disjoint union of the global boundary and the reversed first boundary. -/

namespace DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral

variable {V F : Type*} [DecidableEq V] [DecidableEq F]

def unpaired (E : Finset (V × V)) : Finset (V × V) :=
  E.filter (fun e => e.swap∉E)

theorem unpaired_partition (A B : Finset (V × V)) (hd : Disjoint A B)
    (hr : ∀ e∈unpaired A,e.swap∈B) :
    unpaired B=unpaired (A∪B) ∪ (unpaired A).image Prod.swap ∧
    Disjoint (unpaired (A∪B)) ((unpaired A).image Prod.swap) := by
  classical
  have hab (e : V×V) (ha : e∈A) (hb : e∈B) : False :=
    Finset.disjoint_left.mp hd ha hb
  constructor
  · ext e
    constructor
    · intro he
      rcases Finset.mem_filter.mp he with ⟨heB,heR⟩
      by_cases hs : e.swap∈A
      · apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨e.swap,?_,Prod.swap_swap e⟩
        exact Finset.mem_filter.mpr ⟨hs,by
          simpa only [Prod.swap_swap] using (show e∉A from fun hh => hab e hh heB)⟩
      · apply Finset.mem_union_left
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_union_right _ heB,by
          simpa only [Finset.mem_union,not_or] using And.intro hs heR⟩
    · intro he
      rcases Finset.mem_union.mp he with he | he
      · rcases Finset.mem_filter.mp he with ⟨heU,heR⟩
        have heB : e∈B := by
          rcases Finset.mem_union.mp heU with heA | heB
          · have hp : e∈unpaired A := Finset.mem_filter.mpr
              ⟨heA,fun hh => heR (Finset.mem_union_left _ hh)⟩
            exact False.elim (heR (Finset.mem_union_right _ (hr e hp)))
          · exact heB
        exact Finset.mem_filter.mpr
          ⟨heB,fun hh => heR (Finset.mem_union_right _ hh)⟩
      · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
        exact Finset.mem_filter.mpr ⟨hr a ha,by
          simpa only [Prod.swap_swap] using
            (show a∉B from fun hh => hab a (Finset.mem_filter.mp ha).1 hh)⟩
  · apply Finset.disjoint_left.mpr
    intro e heU heA
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp heA
    have hn := (Finset.mem_filter.mp heU).2
    apply hn
    simpa only [Prod.swap_swap] using
      Finset.mem_union_left B (Finset.mem_filter.mp ha).1

theorem boundary_partition (S T : Finset F) (E : F→Finset (V×V))
    (hd : Disjoint (allEdges S E) (allEdges T E))
    (hr : ∀ e∈boundaryEdges S E,e.swap∈allEdges T E) :
    boundaryEdges T E = boundaryEdges (S∪T) E ∪
      (boundaryEdges S E).image Prod.swap ∧
    Disjoint (boundaryEdges (S∪T) E) ((boundaryEdges S E).image Prod.swap) := by
  have hS : boundaryEdges S E = unpaired (allEdges S E) := by
    ext e
    simp only [boundaryEdges,unpaired,Finset.mem_filter]
  have hT : boundaryEdges T E = unpaired (allEdges T E) := by
    ext e
    simp only [boundaryEdges,unpaired,Finset.mem_filter]
  have hU : boundaryEdges (S∪T) E = unpaired (allEdges S E ∪ allEdges T E) := by
    ext e
    simp only [boundaryEdges,unpaired,Finset.mem_filter]
    have he : allEdges (S∪T) E = allEdges S E ∪ allEdges T E := by
      exact Finset.union_biUnion
    rw [he]
  have hr' : ∀ e∈unpaired (allEdges S E),e.swap∈allEdges T E := by
    intro e he
    apply hr e
    rwa [hS]
  rw [hT,hU,hS]
  exact unpaired_partition (allEdges S E) (allEdges T E) hd hr'

end DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral

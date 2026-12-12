module

public import DiskCovering.N13.Lower.Residual.Search.FacetSearch
public import DiskCovering.N13.Lower.Combinatorics.ImageIndex

@[expose] public section

namespace DiskCovering.N13.Lower.Classification.FacetGeometry

open DiskCovering.N13.Lower.Energy.Metric Residual.Search.FacetSearch

def ids (s : Facets) : List Nat :=
  (List.range 286).filter (fun i => decide (i ∈ s))

theorem mem_ids {s : Facets} {i : Nat} : i ∈ ids s ↔ i < 286 ∧ i ∈ s := by
  simp [ids]

/-- Enumerate the selected valid face IDs in their original increasing order. -/
def sortedIds (s : Facets) : List Nat :=
  (s.filter (· < 286)).sort

@[csimp] theorem ids_eq_sortedIds : ids = sortedIds := by
  funext s
  apply List.SortedLT.eq_of_mem_iff
  · exact ((List.sortedLT_range 286).pairwise.filter _).sortedLT
  · exact Finset.sortedLT_sort _
  · intro i
    simp only [mem_ids, sortedIds, Finset.mem_sort, Finset.mem_filter, and_comm]

def allowedTable (b : Nat) : Array Bool :=
  (Array.range 286).map (fun id => !directCheck b [DiskCovering.N13.Lower.Combinatorics.Orbit.triples.getD id (13,13,13)])

def allow (b : Nat) : Nat → Bool :=
  let table := allowedTable b
  fun id => table.getD id false

noncomputable def restrictTo {b : Nat} {xs ys : List Triple} (P : Physical b xs)
    (h : ∀ f ∈ ys, f ∈ xs) : Physical b ys :=
  { P with witnessRod := fun f hf j hj => P.witnessRod f (h f hf) j hj }

theorem allowed_of_real {b : Nat} {s : Facets} (P : Physical b (DiskCovering.N13.Lower.Combinatorics.ImageIndex.faces (ids s)))
    {f : Nat} (hr : f < 286) (hf : f ∈ s) : allow b f = true := by
  let t := DiskCovering.N13.Lower.Combinatorics.Orbit.triples.getD f (13,13,13)
  have ht : t ∈ DiskCovering.N13.Lower.Combinatorics.ImageIndex.faces (ids s) := List.mem_map.mpr ⟨f,mem_ids.mpr ⟨hr,hf⟩,rfl⟩
  have hsub : ∀ g ∈ [t], g ∈ DiskCovering.N13.Lower.Combinatorics.ImageIndex.faces (ids s) := by
    intro g hg
    exact (List.mem_singleton.mp hg).symm ▸ ht
  have hno : directCheck b [t] ≠ true := fun h => direct_false (restrictTo P hsub) h
  have hfalse := Bool.eq_false_iff.mpr hno
  unfold allow allowedTable
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_map,Array.getElem?_range,ite_eq_left hr]
  change !directCheck b [t] = true
  rw [hfalse]
  rfl

def used (s : Facets) : Bool :=
  (List.range 13).all fun v => (ids s).any fun f => decide (v ∈ vertices (DiskCovering.N13.Lower.Combinatorics.Orbit.triples.getD f (13,13,13)))

def closedEdges (b : Nat) (s : Facets) : Bool :=
  (List.range 169).all fun e => !required b s e

theorem closedEdges_target {b : Nat} {a : Nat → Bool} {s : Facets} (T : Target b a s) :
    closedEdges b s = true := by
  apply List.all_eq_true.mpr
  intro edge _
  unfold required
  by_cases he : boundaryEdge b edge = true ∨ 0 < multiplicity s edge
  · have hm := T.fullEdge edge he
    simp [hm]
  · have hb : boundaryEdge b edge ≠ true := fun h => he (.inl h)
    have hz : multiplicity s edge = 0 := by
      by_contra hn
      exact he (.inr (Nat.zero_lt_of_ne_zero hn))
    simp [hb,hz]

theorem used_of_covered {s : Facets}
    (h : ∀ v : Fin 13, ∃ f ∈ DiskCovering.N13.Lower.Combinatorics.ImageIndex.faces (ids s), v.val ∈ vertices f) : used s = true := by
  apply List.all_eq_true.mpr
  intro v hv
  obtain ⟨t,ht,hv'⟩ := h ⟨v,List.mem_range.mp hv⟩
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
  exact List.any_eq_true.mpr ⟨i,hi,decide_eq_true hv'⟩

end DiskCovering.N13.Lower.Classification.FacetGeometry

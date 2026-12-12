module

public import DiskCovering.Exact.Certificate.FiniteBitset
public import DiskCovering.N27.Lower.Exact.Bundle00
public import DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset

@[expose] public section

/-! Necessary and possible graphs of a complete product node.

Each selected option contributes its original edge mask. The lower graph
contains the intersection over the remaining options of each factor;
the upper graph contains their union. These are proved bounds for EVERY
complete choice in the node, not heuristics for a sampled completion.
-/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.ProductGraphBounds

open DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval
open DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport

structure Domain where
  arity : Array Nat
  base : Nat
  option : (j : Fin arity.size) → Fin (arity[j.val]) → Nat

abbrev Choice (d : Domain) := (j : Fin d.arity.size) → Fin (d.arity[j.val])

def choiceValues {d : Domain} (q : Choice d) : DiskCovering.N27.Lower.Exact.ProductDispatch.Choice d.arity :=
  fun j => (q j).val

def selected (d : Domain) (selections : Array Nat) (j : Fin d.arity.size) :
    List (Fin (d.arity[j.val])) :=
  (List.finRange (d.arity[j.val])).filter fun i =>
    (selections[j.val]?.getD 0).testBit i.val

def selectedMasks (d : Domain) (selections : Array Nat) (j : Fin d.arity.size) : List Nat :=
  (selected d selections j).map (d.option j)

def intersection (masks : List Nat) : Nat :=
  masks.foldr (· &&& ·) (2^729-1)

theorem intersection_edge {masks : List Nat} {m : Nat} (hm : m ∈ masks)
    {a b : Fin 27} (h : DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge (intersection masks) a b=true) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge m a b=true := by
  induction masks with
  | nil => simp at hm
  | cons x xs ih =>
      have hh : DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge x a b=true ∧
          DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge (intersection xs) a b=true := by
        simpa only [intersection,List.foldr_cons,DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge_and,Bool.and_eq_true] using h
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hh.1
      · exact ih hm hh.2

def lower (d : Domain) (selections : Array Nat) : Nat :=
  d.base ||| DiskCovering.Exact.Certificate.FiniteBitset.union ((List.finRange d.arity.size).map fun j =>
    intersection (selectedMasks d selections j))

def upper (d : Domain) (selections : Array Nat) : Nat :=
  d.base ||| DiskCovering.Exact.Certificate.FiniteBitset.union ((List.finRange d.arity.size).map fun j =>
    DiskCovering.Exact.Certificate.FiniteBitset.union (selectedMasks d selections j))

def full (d : Domain) (q : Choice d) : Nat :=
  d.base ||| DiskCovering.Exact.Certificate.FiniteBitset.union ((List.finRange d.arity.size).map fun j => d.option j (q j))

theorem selected_choice {d : Domain} {node : DiskCovering.N27.Lower.Exact.ProductDispatch.Node} {q : Choice d}
    (hq : DiskCovering.N27.Lower.Exact.ProductDispatch.Allowed d.arity node (choiceValues q)) (j : Fin d.arity.size) :
    q j ∈ selected d node.selections j := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_finRange _,(hq j).2⟩

theorem lower_edge {d : Domain} {node : DiskCovering.N27.Lower.Exact.ProductDispatch.Node} {q : Choice d}
    (hq : DiskCovering.N27.Lower.Exact.ProductDispatch.Allowed d.arity node (choiceValues q))
    (a b : Fin 27) (h : DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge (lower d node.selections) a b=true) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge (full d q) a b=true := by
  have hh : DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge d.base a b=true ∨
      DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge (DiskCovering.Exact.Certificate.FiniteBitset.union ((List.finRange d.arity.size).map fun j =>
        intersection (selectedMasks d node.selections j))) a b=true := by
    simpa only [lower,DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge_or,Bool.or_eq_true] using h
  rw [full,DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge_or,Bool.or_eq_true]
  rcases hh with hh | hh
  · exact Or.inl hh
  · right
    obtain ⟨m,hm,he⟩ := (DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge_union _ a b).mp hh
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    have selected : d.option j (q j) ∈ selectedMasks d node.selections j :=
      List.mem_map.mpr ⟨q j,selected_choice hq j,rfl⟩
    exact (DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge_union _ a b).mpr ⟨d.option j (q j),
      List.mem_map.mpr ⟨j,hj,rfl⟩,intersection_edge selected he⟩

theorem upper_edge {d : Domain} {node : DiskCovering.N27.Lower.Exact.ProductDispatch.Node} {q : Choice d}
    (hq : DiskCovering.N27.Lower.Exact.ProductDispatch.Allowed d.arity node (choiceValues q))
    (a b : Fin 27) (h : DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge (full d q) a b=true) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge (upper d node.selections) a b=true := by
  have hh : DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge d.base a b=true ∨
      DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge (DiskCovering.Exact.Certificate.FiniteBitset.union ((List.finRange d.arity.size).map fun j =>
        d.option j (q j))) a b=true := by
    simpa only [full,DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge_or,Bool.or_eq_true] using h
  rw [upper,DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge_or,Bool.or_eq_true]
  rcases hh with hh | hh
  · exact Or.inl hh
  · right
    obtain ⟨m,hm,he⟩ := (DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge_union _ a b).mp hh
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    apply (DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge_union _ a b).mpr
    refine ⟨DiskCovering.Exact.Certificate.FiniteBitset.union (selectedMasks d node.selections j),
      List.mem_map.mpr ⟨j,hj,rfl⟩,?_⟩
    exact (DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge_union _ a b).mpr ⟨d.option j (q j),
      List.mem_map.mpr ⟨q j,selected_choice hq j,rfl⟩,he⟩

theorem lower_included {B : Nat} (owners : Fin B → Fin 27)
    {d : Domain} {node : DiskCovering.N27.Lower.Exact.ProductDispatch.Node} {q : Choice d}
    (hq : DiskCovering.N27.Lower.Exact.ProductDispatch.Allowed d.arity node (choiceValues q)) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch.Included (DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.target owners (lower d node.selections))
      (DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.target owners (full d q)) := ⟨rfl,lower_edge hq⟩

theorem upper_included {B : Nat} (owners : Fin B → Fin 27)
    {d : Domain} {node : DiskCovering.N27.Lower.Exact.ProductDispatch.Node} {q : Choice d}
    (hq : DiskCovering.N27.Lower.Exact.ProductDispatch.Allowed d.arity node (choiceValues q)) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch.Included (DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.target owners (full d q))
      (DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.target owners (upper d node.selections)) := ⟨rfl,upper_edge hq⟩

/-- The same original physical relabeling is retained when a node closes
by a necessary subnet. The selector and the actual hit are conclusions. -/
theorem source_leaf_excluded {n : Nat} (owners : Fin (n+1) → Fin 27)
    {d : Domain} {node : DiskCovering.N27.Lower.Exact.ProductDispatch.Node} {q : Choice d}
    (hq : DiskCovering.N27.Lower.Exact.ProductDispatch.Allowed d.arity node (choiceValues q))
    (exit : Target (n+1) 27)
    (hit : DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch.Included exit
      (DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.target owners (lower d node.selections)))
    (excluded : DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch.Excluded exit) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch.Excluded (DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.target owners (full d q)) :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch.mono (DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch.included_trans hit (lower_included owners hq)) excluded




end DiskCovering.N27.Lower.Residual.PhaseClosure.ProductGraphBounds

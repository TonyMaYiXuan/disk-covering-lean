module

public import DiskCovering.Combinatorics.RootBlock
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
A two-neighbor closure and a sharp finite-complement bound for the root
block.  These facts use the original deletion paths only.  In particular,
the counting argument does not need a supplied block-cut decomposition or
a planar outer-boundary theorem.
-/

namespace DiskCovering.Combinatorics.RootBlock

open Relation
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop)

/-- Two different neighbors in the root block force the vertex itself
into that block.  For each deleted vertex, one of the two neighbors remains
available as the final step of an avoiding path. -/
theorem mem_of_two_neighbors
    (hsymm : ∀ x y, R x y → R y x) {root v a b : V}
    (ha : a ∈ block R root) (hb : b ∈ block R root) (hab : a ≠ b)
    (hva : R v a) (hvb : R v b) : v ∈ block R root := by
  have ha' := (mem_block R).mp ha
  have hb' := (mem_block R).mp hb
  apply (mem_block R).mpr
  refine ⟨ha'.1.tail (hsymm _ _ hva), ?_⟩
  intro s hsroot hsv
  by_cases hsa : s=a
  · have hsb : s≠b := fun he => hab (hsa.symm.trans he)
    exact (hb'.2 s hsroot hsb).tail R hsv.symm (hsymm _ _ hvb)
  · exact (ha'.2 s hsroot hsa).tail R hsv.symm (hsymm _ _ hva)

/-- A vertex outside the root block has at most one neighbor in it. -/
theorem outside_neighbor_unique
    (hsymm : ∀ x y, R x y → R y x) {root v a b : V}
    (hv : v ∉ block R root) (ha : a ∈ block R root)
    (hb : b ∈ block R root) (hva : R v a) (hvb : R v b) : a=b := by
  by_contra hab
  exact hv (mem_of_two_neighbors R hsymm ha hb hab hva hvb)

/-- An outside vertex loses itself from the outside neighbor set and can
gain at most one inside neighbor.  Its degree is therefore bounded by the
entire complement of the root block, including that vertex. -/
theorem outside_neighbor_card_le
    (hloop : ∀ v, ¬R v v) (hsymm : ∀ x y, R x y → R y x)
    {root v : V} (hv : v ∉ block R root) :
    (Finset.univ.filter (R v)).card ≤ (Finset.univ \ block R root).card := by
  classical
  let N : Finset V := Finset.univ.filter (R v)
  let Q : Finset V := block R root
  have hinside : (N ∩ Q).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have ha' := Finset.mem_inter.mp ha
    have hb' := Finset.mem_inter.mp hb
    exact outside_neighbor_unique R hsymm hv ha'.2 hb'.2
      (Finset.mem_filter.mp ha'.1).2 (Finset.mem_filter.mp hb'.1).2
  have hvN : v ∉ N \ Q := by
    intro hh
    exact hloop v (Finset.mem_filter.mp (Finset.mem_sdiff.mp hh).1).2
  have hsubset : insert v (N \ Q) ⊆ Finset.univ \ Q := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
    · exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
  have houtside := Finset.card_le_card hsubset
  rw [Finset.card_insert_of_notMem hvN] at houtside
  have hparts := Finset.card_sdiff_add_card_inter N Q
  change N.card ≤ (Finset.univ \ Q).card
  omega

/-- A degree larger than the block complement forces membership.  The
addition form avoids truncated subtraction in downstream cardinality
arguments. -/
theorem mem_of_card_add_degree
    (hloop : ∀ v, ¬R v v) (hsymm : ∀ x y, R x y → R y x)
    {root v : V}
    (hlarge : Fintype.card V <
      (block R root).card + (Finset.univ.filter (R v)).card) :
    v ∈ block R root := by
  by_contra hv
  have hdegree := outside_neighbor_card_le R hloop hsymm hv
  have hparts := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (block R root))
  rw [Finset.card_univ] at hparts
  omega

end
end DiskCovering.Combinatorics.RootBlock

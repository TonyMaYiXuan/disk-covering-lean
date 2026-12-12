module

public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Tactic

@[expose] public section

/-! A finite balanced directed edge family decomposes into simple directed
cycles.  The weight theorem retains an actual nonzero-weight cycle and does
not assume a planar embedding, an orientation of angles, or a vertex bound. -/

namespace DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

open scoped BigOperators
open Function

variable {V : Type*} [Fintype V] [DecidableEq V]

def outgoing (E : Finset (V × V)) (v : V) : Finset (V × V) :=
  E.filter (fun e => e.1 = v)

def incoming (E : Finset (V × V)) (v : V) : Finset (V × V) :=
  E.filter (fun e => e.2 = v)

def Balanced (E : Finset (V × V)) : Prop :=
  ∀ v, (outgoing E v).card = (incoming E v).card

theorem finRotate_val {n : ℕ} (i : Fin n) :
    (finRotate n i).val = (i.val + 1) % n := by
  have := i.neZero
  simp [finRotate_apply, Fin.add_def, Nat.add_mod_mod]

/-- Iterating the actual cyclic successor advances the original label by
exactly the iteration count, including across the chosen seam. -/
theorem finRotate_iterate_val {n : ℕ} (k : ℕ) (i : Fin n) :
    ((finRotate n)^[k] i).val = (i.val + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
      rw [Function.iterate_succ_apply', finRotate_val, ih]
      simp only [Nat.mod_add_mod, Nat.add_assoc]

/-- A finite successor map always has a point of positive period. -/
theorem finite_successor_has_periodic_point {α : Type*} [Fintype α] [Nonempty α]
    (f : α → α) : ∃ x, x ∈ periodicPts f := by
  classical
  let a : α := Classical.arbitrary α
  let N := Fintype.card α
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (N+1) => f^[k.val] a) (by simpa only [Fintype.card_fin] using Nat.lt_succ_self N)
  have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hmake (i j : Fin (N+1)) (hlt : i.val < j.val)
      (he : f^[i.val] a = f^[j.val] a) : ∃ x, x ∈ periodicPts f := by
    let x := f^[i.val] a
    have hp : IsPeriodicPt f (j.val-i.val) x := by
      change f^[j.val-i.val] (f^[i.val] a) = f^[i.val] a
      rw [← iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]
      exact he.symm
    exact ⟨x, mk_mem_periodicPts (by omega) hp⟩
  rcases lt_or_gt_of_ne hv with h | h
  · exact hmake i j h he
  · exact hmake j i h he.symm

/-- The same data as a simple directed cycle; the cyclic successor is the
standard finite permutation, so both in-degree and out-degree are one. -/
structure SimpleCycle (E : Finset (V × V)) where
  length : ℕ
  length_pos : 0 < length
  vertex : Fin length → V
  vertex_injective : Function.Injective vertex
  edge_mem : ∀ i, (vertex i, vertex (finRotate length i)) ∈ E

noncomputable def SimpleCycle.edges {E : Finset (V × V)} (c : SimpleCycle E) :
    Finset (V × V) :=
  Finset.univ.image (fun i : Fin c.length => (c.vertex i, c.vertex (finRotate c.length i)))

omit [Fintype V] in
theorem SimpleCycle.edges_subset {E : Finset (V × V)} (c : SimpleCycle E) :
    c.edges ⊆ E := by
  classical
  intro e he
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  exact c.edge_mem i

omit [Fintype V] [DecidableEq V] in
theorem SimpleCycle.edge_map_injective {E : Finset (V × V)} (c : SimpleCycle E) :
    Function.Injective (fun i : Fin c.length => (c.vertex i, c.vertex (finRotate c.length i))) := by
  intro i j h
  exact c.vertex_injective (congrArg Prod.fst h)

omit [Fintype V] in
theorem SimpleCycle.edges_nonempty {E : Finset (V × V)} (c : SimpleCycle E) :
    c.edges.Nonempty := by
  classical
  have : Nonempty (Fin c.length) := ⟨⟨0, c.length_pos⟩⟩
  exact Finset.image_nonempty.mpr Finset.univ_nonempty

/-- Vertices with an outgoing edge.  Balance ensures the head of every edge
is active as well, so following edges defines a total finite successor map. -/
private abbrev Active (E : Finset (V × V)) :=
  {v : V // (outgoing E v).Nonempty}

private noncomputable def activeSucc {E : Finset (V × V)} (hbal : Balanced E)
    (x : Active E) : Active E := by
  classical
  let e := Classical.choose x.property
  have he : e ∈ outgoing E x.val := Classical.choose_spec x.property
  have hin : (incoming E e.2).Nonempty := by
    refine ⟨e, ?_⟩
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, rfl⟩
  have hout : (outgoing E e.2).Nonempty := by
    apply Finset.card_pos.mp
    rw [hbal e.2]
    exact Finset.card_pos.mpr hin
  exact ⟨e.2, hout⟩

omit [Fintype V] in
private theorem activeSucc_edge {E : Finset (V × V)} (hbal : Balanced E)
    (x : Active E) : (x.val, (activeSucc hbal x).val) ∈ E := by
  classical
  let e := Classical.choose x.property
  have he : e ∈ outgoing E x.val := Classical.choose_spec x.property
  have hf : e.1 = x.val := (Finset.mem_filter.mp he).2
  change (x.val, e.2) ∈ E
  rw [← hf]
  simpa using (Finset.mem_filter.mp he).1

/-- Every nonempty balanced directed family contains a simple directed cycle. -/
theorem exists_simpleCycle {E : Finset (V × V)} (hbal : Balanced E)
    (hne : E.Nonempty) : Nonempty (SimpleCycle E) := by
  classical
  obtain ⟨e, he⟩ := hne
  have : Nonempty (Active E) := ⟨⟨e.1, ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩⟩⟩
  let f : Active E → Active E := activeSucc hbal
  obtain ⟨x, hx⟩ := finite_successor_has_periodic_point f
  let n := minimalPeriod f x
  have hn : 0 < n := minimalPeriod_pos_of_mem_periodicPts hx
  refine ⟨{
    length := n
    length_pos := hn
    vertex := fun i => (f^[i.val] x).val
    vertex_injective := ?_
    edge_mem := ?_ }⟩
  · intro i j hij
    apply Fin.ext
    apply iterate_injOn_Iio_minimalPeriod i.isLt j.isLt
    exact Subtype.ext hij
  · intro i
    have hperiod : f^[(finRotate n i).val] x = f^[i.val + 1] x := by
      rw [finRotate_val]
      exact iterate_mod_minimalPeriod_eq
    rw [hperiod, iterate_succ_apply']
    exact activeSucc_edge hbal (f^[i.val] x)

omit [Fintype V] in
/-- A simple cycle has one incoming edge for each outgoing edge. -/
theorem SimpleCycle.balanced {E : Finset (V × V)} (c : SimpleCycle E) :
    Balanced c.edges := by
  classical
  intro v
  let edge : Fin c.length → V × V :=
    fun i => (c.vertex i, c.vertex (finRotate c.length i))
  let ins : Finset (Fin c.length) := Finset.univ.filter
    (fun i => c.vertex (finRotate c.length i) = v)
  let outs : Finset (Fin c.length) := Finset.univ.filter (fun i => c.vertex i = v)
  have hin : incoming c.edges v = ins.image edge := by
    simp [incoming, SimpleCycle.edges, ins, edge, Finset.filter_image]
  have hout : outgoing c.edges v = outs.image edge := by
    simp [outgoing, SimpleCycle.edges, outs, edge, Finset.filter_image]
  have himage : ins.image (finRotate c.length) = outs := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro hi
      let j := (finRotate c.length).symm i
      have hj : finRotate c.length j = i := (finRotate c.length).apply_symm_apply i
      refine Finset.mem_image.mpr ⟨j, ?_, hj⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hj]
        exact (Finset.mem_filter.mp hi).2⟩
  have hcard : ins.card = outs.card := by
    rw [← himage, Finset.card_image_of_injective _ (finRotate c.length).injective]
  rw [hout, hin, Finset.card_image_of_injective _ c.edge_map_injective,
    Finset.card_image_of_injective _ c.edge_map_injective]
  exact hcard.symm

omit [Fintype V] in
/-- Removing a balanced subfamily preserves balance. -/
theorem balanced_sdiff {E F : Finset (V × V)} (hE : Balanced E)
    (hF : Balanced F) (hsub : F ⊆ E) : Balanced (E \ F) := by
  classical
  intro v
  have houtsub : outgoing F v ⊆ outgoing E v := by
    intro e he
    exact Finset.mem_filter.mpr ⟨hsub (Finset.mem_filter.mp he).1,
      (Finset.mem_filter.mp he).2⟩
  have hinsub : incoming F v ⊆ incoming E v := by
    intro e he
    exact Finset.mem_filter.mpr ⟨hsub (Finset.mem_filter.mp he).1,
      (Finset.mem_filter.mp he).2⟩
  have hout : outgoing (E \ F) v = outgoing E v \ outgoing F v := by
    ext e
    simp only [outgoing, Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hin : incoming (E \ F) v = incoming E v \ incoming F v := by
    ext e
    simp only [incoming, Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [hout, hin, Finset.card_sdiff_of_subset houtsub,
    Finset.card_sdiff_of_subset hinsub, hE v, hF v]

/-- A nonzero total weight on a balanced directed family has a simple
directed cycle of nonzero weight.  No special identity for the weight is
required: zero-weight cycles can simply be removed. -/
theorem exists_nonzero_weight_cycle (E : Finset (V × V)) (w : V → V → ℝ)
    (hbal : Balanced E) (hsum : (∑ e ∈ E, w e.1 e.2) ≠ 0) :
    ∃ c : SimpleCycle E, (∑ i : Fin c.length,
      w (c.vertex i) (c.vertex (finRotate c.length i))) ≠ 0 := by
  classical
  revert hbal hsum
  induction E using Finset.strongInduction with
  | H E ih =>
    intro hbal hsum
    have hne : E.Nonempty := by
      by_contra he
      have : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
      subst E
      simp at hsum
    obtain ⟨c⟩ := exists_simpleCycle hbal hne
    by_cases hc : (∑ i : Fin c.length,
        w (c.vertex i) (c.vertex (finRotate c.length i))) ≠ 0
    · exact ⟨c, hc⟩
    · have hzero : (∑ e ∈ c.edges, w e.1 e.2) = 0 := by
        rw [SimpleCycle.edges, Finset.sum_image c.edge_map_injective.injOn]
        exact not_ne_iff.mp hc
      have hsum' : (∑ e ∈ E \ c.edges, w e.1 e.2) ≠ 0 := by
        rw [Finset.sum_sdiff_eq_sub c.edges_subset, hzero, sub_zero]
        exact hsum
      obtain ⟨c', hc'⟩ := ih (E \ c.edges)
        (Finset.sdiff_ssubset c.edges_subset c.edges_nonempty)
        (balanced_sdiff hbal c.balanced c.edges_subset) hsum'
      exact ⟨⟨c'.length, c'.length_pos, c'.vertex, c'.vertex_injective,
        fun i => (Finset.mem_sdiff.mp (c'.edge_mem i)).1⟩, hc'⟩

omit [Fintype V] [DecidableEq V] in
/-- If self-loops and opposite directed pairs are absent, a simple directed
cycle has at least three vertices. -/
theorem SimpleCycle.length_ge_three {E : Finset (V × V)} (c : SimpleCycle E)
    (hself : ∀ x, (x, x) ∉ E)
    (hrev : ∀ x y, (x, y) ∈ E → (y, x) ∉ E) : 3 ≤ c.length := by
  rcases c with ⟨n, hn, v, hv, he⟩
  change 3 ≤ n
  match n with
  | 0 => omega
  | 1 =>
      have h := he (0 : Fin 1)
      have hr : finRotate 1 (0 : Fin 1) = 0 := Subsingleton.elim _ _
      have hloop : (v 0, v 0) ∈ E := by simpa [hr] using h
      exact False.elim (hself (v 0) hloop)
  | 2 =>
      have hr01 : finRotate 2 (0 : Fin 2) = 1 := by decide
      have hr10 : finRotate 2 (1 : Fin 2) = 0 := by decide
      have h01 : (v 0, v 1) ∈ E := by simpa [hr01] using he (0 : Fin 2)
      have h10 : (v 1, v 0) ∈ E := by simpa [hr10] using he (1 : Fin 2)
      exact False.elim (hrev (v 0) (v 1) h01 h10)
  | k + 3 => omega

end DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

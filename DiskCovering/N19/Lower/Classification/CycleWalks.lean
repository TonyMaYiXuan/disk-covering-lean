module

public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

@[expose] public section

/-! Actual walks on a finite simple cycle, including a path avoiding any
specified vertex.  This is the finite deletion argument used by the N19
III patch; no connectedness or planar filling is postulated. -/

namespace DiskCovering.N19.Lower.Classification.CycleWalks

open Geometry.FiniteComplex.FiniteDirectedCycles
open scoped Classical
noncomputable section

variable {V : Type*}

theorem path {k : ℕ} (_hk : 0 < k) (G : SimpleGraph V)
    (c : Fin k → V)
    (hedge : ∀ i, G.Adj (c i) (c (finRotate k i)))
    (a b : Fin k) :
    ∃ p : G.Walk (c a) (c b), ∀ z ∈ p.support, ∃ i, c i = z := by
  let f : SimpleGraph.pathGraph k →g G := {
    toFun := c
    map_rel' := by
      intro i j hij
      rcases SimpleGraph.pathGraph_adj.mp hij with hij | hji
      · have he : finRotate k i = j := by
          apply Fin.ext
          rw [finRotate_val, hij, Nat.mod_eq_of_lt j.isLt]
        simpa only [he] using hedge i
      · have he : finRotate k j = i := by
          apply Fin.ext
          rw [finRotate_val, hji, Nat.mod_eq_of_lt i.isLt]
        have hh : G.Adj (c j) (c i) := by simpa only [he] using hedge j
        exact hh.symm }
  obtain ⟨p⟩ := SimpleGraph.preconnected_pathGraph k a b
  refine ⟨p.map f, ?_⟩
  intro z hz
  rw [SimpleGraph.Walk.support_map] at hz
  obtain ⟨i, _hi, hiz⟩ := List.mem_map.mp hz
  exact ⟨i, hiz⟩

theorem avoiding_path {k : ℕ} (hk : 0 < k) (G : SimpleGraph V)
    (c : Fin k → V) (hc : Function.Injective c)
    (hedge : ∀ i, G.Adj (c i) (c (finRotate k i)))
    (v a b : Fin k) (ha : a ≠ v) (hb : b ≠ v) :
    ∃ p : G.Walk (c a) (c b),
      (∀ z ∈ p.support, ∃ i, c i = z) ∧ c v ∉ p.support := by
  let : NeZero k := ⟨ne_of_gt hk⟩
  let shift (i : Fin (k - 1)) : Fin k := ⟨i.val + 1, by omega⟩
  have hshift_ne (i : Fin (k - 1)) : shift i ≠ 0 := by
    intro he
    have hv := congrArg Fin.val he
    simp only [shift, Fin.val_zero] at hv
    omega
  let r (i : Fin (k - 1)) : {j : Fin k // j ≠ v} :=
    ⟨v + shift i, by
      intro he
      exact hshift_ne i ((add_left_cancel (show v + shift i = v + 0 by simpa using he)))⟩
  have hrinj : Function.Injective r := by
    intro i j hij
    have he : shift i = shift j := add_left_cancel (congrArg Subtype.val hij)
    apply Fin.ext
    have hv := congrArg Fin.val he
    dsimp [shift] at hv
    omega
  have hrcard : Fintype.card (Fin (k - 1)) =
      Fintype.card {j : Fin k // j ≠ v} := by
    simp
  have hrsurj : Function.Surjective r :=
    ((Fintype.bijective_iff_injective_and_card r).mpr ⟨hrinj, hrcard⟩).2
  have hrstep (i j : Fin (k - 1)) (hij : i.val + 1 = j.val) :
      finRotate k (r i).val = (r j).val := by
    have hs : shift i + 1 = shift j := by
      have hh : i.val + 1 + 1 < k := by omega
      apply Fin.ext
      change (i.val + 1 + (1 % k)) % k = j.val + 1
      have hk1 : 1 < k := by omega
      rw [Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt hh, hij]
    change finRotate k (v + shift i) = v + shift j
    rw [finRotate_apply, add_assoc, hs]
  let f : SimpleGraph.pathGraph (k - 1) →g G := {
    toFun := fun i => c (r i).val
    map_rel' := by
      intro i j hij
      rcases SimpleGraph.pathGraph_adj.mp hij with hij | hji
      · simpa only [hrstep i j hij] using hedge (r i).val
      · have hh : G.Adj (c (r j).val) (c (r i).val) := by
          simpa only [hrstep j i hji] using hedge (r j).val
        exact hh.symm }
  obtain ⟨ia, hia⟩ := hrsurj ⟨a, ha⟩
  obtain ⟨ib, hib⟩ := hrsurj ⟨b, hb⟩
  have hia' : (r ia).val = a := congrArg Subtype.val hia
  have hib' : (r ib).val = b := congrArg Subtype.val hib
  obtain ⟨p⟩ := SimpleGraph.preconnected_pathGraph (k - 1) ia ib
  have hprop : ∀ z ∈ (p.map f).support,
      (∃ i, c i = z) ∧ z ≠ c v := by
    intro z hz
    rw [SimpleGraph.Walk.support_map] at hz
    obtain ⟨i, _hi, rfl⟩ := List.mem_map.mp hz
    refine ⟨⟨(r i).val, rfl⟩, ?_⟩
    intro he
    exact (r i).property (hc he)
  have hp : ∃ q : G.Walk (c (r ia).val) (c (r ib).val),
      (∀ z ∈ q.support, ∃ i, c i = z) ∧ c v ∉ q.support := by
    refine ⟨p.map f, fun z hz => (hprop z hz).1, ?_⟩
    intro hv
    exact (hprop (c v) hv).2 rfl
  subst a
  subst b
  exact hp

end
end DiskCovering.N19.Lower.Classification.CycleWalks

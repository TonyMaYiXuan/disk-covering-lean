module

public import Mathlib.Tactic

@[expose] public section

/-! A path whose exterior vertices occur only at its two ends has one
connected interior block.  If that block has a unique consecutive edge,
every interior vertex is an endpoint of that edge. -/

namespace DiskCovering.Geometry.FiniteComplex.FinitePathInner

/-- A listed consecutive pair retains its exact two original positions. -/
theorem index_of_consecutive_pair {α : Type*} (xs : List α) (a b : α)
    (h : (a,b) ∈ xs.zip xs.tail) :
    ∃ (k : ℕ), ∃ (hk : k+1 < xs.length), xs[k]'(by omega) = a ∧ xs[k+1]'hk = b := by
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp h
  rw [List.getElem?_zip_eq_some] at hk
  simp only [List.getElem?_tail] at hk
  obtain ⟨h0,he0⟩ := List.getElem?_eq_some_iff.mp hk.1
  obtain ⟨h1,he1⟩ := List.getElem?_eq_some_iff.mp hk.2
  exact ⟨k,h1,he0,he1⟩

theorem consecutive_pair_at_index {α : Type*} (xs : List α) (k : ℕ)
    (hk : k+1 < xs.length) :
    (xs[k]'(by omega),xs[k+1]'hk) ∈ xs.zip xs.tail := by
  apply List.mem_iff_getElem?.mpr
  refine ⟨k,?_⟩
  apply List.getElem?_zip_eq_some.mpr
  simp [List.getElem?_tail,show k < xs.length by omega,hk]

/-- A no-repeat path uses each unordered pair at most once. -/
theorem unique_consecutive_unordered_pair {α : Type*} (xs : List α) (hn : xs.Nodup)
    (p q : ℕ) (hp : p+1 < xs.length) (hq : q+1 < xs.length)
    (he : s(xs[p]'(by omega),xs[p+1]'hp) = s(xs[q]'(by omega),xs[q+1]'hq)) :
    p = q := by
  rcases Sym2.eq_iff.mp he with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · exact (hn.getElem_inj_iff).mp h0
  · have h0' : p = q+1 := (hn.getElem_inj_iff).mp h0
    have h1' : p+1 = q := (hn.getElem_inj_iff).mp h1
    omega

/-- On a no-repeat path, a vertex adjacent to an endpoint lies at the
first or penultimate interior position. -/
theorem adjacent_to_endpoint_position {α : Type*} (xs : List α)
    (hn : xs.Nodup) (hl : 2 ≤ xs.length) (j : ℕ) (hj : j < xs.length)
    (h : (xs[0]'(by omega),xs[j]'hj) ∈ xs.zip xs.tail ∨
      (xs[j]'hj,xs[0]'(by omega)) ∈ xs.zip xs.tail ∨
      (xs[xs.length-1]'(by omega),xs[j]'hj) ∈ xs.zip xs.tail ∨
      (xs[j]'hj,xs[xs.length-1]'(by omega)) ∈ xs.zip xs.tail) :
    j = 1 ∨ j+2 = xs.length := by
  rcases h with h | h | h | h
  · obtain ⟨k,hk,he0,he1⟩ := index_of_consecutive_pair xs _ _ h
    have hk0 : k = 0 := (hn.getElem_inj_iff).mp he0
    have hjk : k+1 = j := (hn.getElem_inj_iff).mp he1
    left; omega
  · obtain ⟨k,hk,he0,he1⟩ := index_of_consecutive_pair xs _ _ h
    have hk0 : k+1 = 0 := (hn.getElem_inj_iff).mp he1
    omega
  · obtain ⟨k,hk,he0,he1⟩ := index_of_consecutive_pair xs _ _ h
    have hkLast : k = xs.length-1 := (hn.getElem_inj_iff).mp he0
    omega
  · obtain ⟨k,hk,he0,he1⟩ := index_of_consecutive_pair xs _ _ h
    have hkLast : k+1 = xs.length-1 := (hn.getElem_inj_iff).mp he1
    have hjk : k = j := (hn.getElem_inj_iff).mp he0
    right; omega

/-- This positional formulation lets the consumer prove the two endpoint
conditions from its own actual neighbor path, without choosing coordinates. -/
theorem inner_vertices_of_unique_step {α : Type*} (xs : List α) (P : α → Prop)
    (p : ℕ) (hp : p+1 < xs.length)
    (hfirst : ¬ P (xs[0]'(by omega)))
    (hlast : ¬ P (xs[xs.length-1]'(by omega)))
    (hmid : ∀ k (hk : k < xs.length), 2 ≤ k → k+2 < xs.length → P (xs[k]'hk))
    (hp0 : P (xs[p]'(by omega))) (hp1 : P (xs[p+1]'hp))
    (hsole : ∀ k (hk : k+1 < xs.length), P (xs[k]'(by omega)) →
      P (xs[k+1]'hk) → k = p) :
    ∀ q (hq : q < xs.length), P (xs[q]'hq) → q = p ∨ q = p+1 := by
  intro q hq hqP
  have hqpos : 0 < q := by
    by_contra h
    have he : q = 0 := by omega
    subst q
    exact hfirst hqP
  have hqend : q+1 < xs.length := by
    by_contra h
    have he : q = xs.length-1 := by omega
    subst q
    exact hlast hqP
  have hppos : 0 < p := by
    by_contra h
    have he : p = 0 := by omega
    subst p
    exact hfirst hp0
  have hpend : p+2 < xs.length := by
    by_contra h
    have he : p+1 = xs.length-1 := by omega
    have he' : P (xs[xs.length-1]'(by omega)) := by simpa only [←he] using hp1
    exact hlast he'
  by_cases hqeq : q = p
  · exact Or.inl hqeq
  by_cases hqeq' : q = p+1
  · exact Or.inr hqeq'
  by_cases hqleft : q < p
  · have hbefore : P (xs[p-1]'(by omega)) := by
      by_cases he : q = p-1
      · simpa only [←he] using hqP
      · exact hmid (p-1) (by omega) (by omega) (by omega)
    have hafter : P (xs[(p-1)+1]'(by omega)) := by
      have he : p-1+1 = p := by omega
      simpa only [he] using hp0
    have h := hsole (p-1) (by omega) hbefore hafter
    omega
  · have hafter : P (xs[p+2]'(by omega)) := by
      by_cases he : q = p+2
      · simpa only [←he] using hqP
      · exact hmid (p+2) (by omega) (by omega) (by omega)
    have h := hsole (p+1) (by omega) hp1 hafter
    omega

end DiskCovering.Geometry.FiniteComplex.FinitePathInner

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.FinRange
public import Mathlib.Tactic

@[expose] public section

/-! A bounded finite subset as an increasing list of its original natural
indices. The representation keeps the index bound explicit and never
uses a modular fallback for an out-of-range entry. -/

namespace DiskCovering.N17.Lower.Geometry.FiniteIndexList

def indices {n : ℕ} (E : Finset (Fin n)) : List ℕ :=
  (List.range n).filter (fun j => if h : j < n then decide ((⟨j, h⟩ : Fin n) ∈ E) else false)

theorem mem_indices {n j : ℕ} {E : Finset (Fin n)} :
    j ∈ indices E ↔ ∃ hj : j < n, (⟨j, hj⟩ : Fin n) ∈ E := by
  constructor
  · intro h
    have hh := List.mem_filter.mp h
    have hj : j < n := List.mem_range.mp hh.1
    refine ⟨hj, ?_⟩
    simpa only [dite_eq_left hj, decide_eq_true_eq] using hh.2
  · rintro ⟨hj, he⟩
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr hj, ?_⟩
    simpa only [dite_eq_left hj, decide_eq_true_eq] using he

theorem mem_indices_iff {n : ℕ} (E : Finset (Fin n)) (j : Fin n) :
    j.val ∈ indices E ↔ j ∈ E := by
  rw [mem_indices]
  constructor
  · rintro ⟨hj, he⟩
    exact he
  · intro he
    exact ⟨j.isLt, he⟩

theorem index_lt {n j : ℕ} {E : Finset (Fin n)} (hj : j ∈ indices E) : j < n :=
  (mem_indices.mp hj).choose

theorem indices_nodup {n : ℕ} (E : Finset (Fin n)) : (indices E).Nodup :=
  (List.nodup_range (n := n)).filter _

theorem indices_toFinset {n : ℕ} (E : Finset (Fin n)) :
    (indices E).toFinset = E.image Fin.val := by
  ext j
  simp only [List.mem_toFinset, mem_indices, Finset.mem_image]
  constructor
  · rintro ⟨hj, he⟩
    exact ⟨⟨j, hj⟩, he, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.isLt, hi⟩

theorem indices_length {n : ℕ} (E : Finset (Fin n)) : (indices E).length = E.card := by
  rw [← List.toFinset_card_of_nodup (indices_nodup E), indices_toFinset]
  exact Finset.card_image_of_injective E Fin.val_injective

theorem filter_lt_eq {n : ℕ} (E : Finset (Fin n)) (k : ℕ) :
    (indices E).filter (fun j => decide (j < k)) = indices (E.filter (fun j => j.val < k)) := by
  unfold indices
  rw [List.filter_filter]
  congr 1
  funext j
  by_cases hj : j < n
  · simp [hj, Finset.mem_filter, and_comm]
  · simp [hj]

theorem filter_lt_length {n : ℕ} (E : Finset (Fin n)) (k : ℕ) :
    ((indices E).filter (fun j => decide (j < k))).length =
      (E.filter (fun j => j.val < k)).card := by
  rw [filter_lt_eq, indices_length]

theorem active_lt {n j : ℕ} (E : Finset (Fin n)) (hj : j < n) :
    j + ((indices E).filter (fun e => decide (e < j))).length < n + E.card := by
  have h := List.length_filter_le (fun e => decide (e < j)) (indices E)
  rw [indices_length] at h
  omega

theorem ear_active_succ_lt {n : ℕ} {E : Finset (Fin n)} {j : Fin n} (hj : j ∈ E) :
    j.val + ((indices E).filter (fun e => decide (e < j.val))).length + 1 < n + E.card := by
  have hss : E.filter (fun e => e.val < j.val) ⊂ E := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
    intro he
    have hj' : j ∈ E.filter (fun e => e.val < j.val) := by rw [he]; exact hj
    exact (Nat.lt_irrefl _) (Finset.mem_filter.mp hj').2
  have hcard := Finset.card_lt_card hss
  rw [filter_lt_length]
  have hbound := j.isLt
  omega

end DiskCovering.N17.Lower.Geometry.FiniteIndexList

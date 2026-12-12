module

public import DiskCovering.N29.Lower.B16.K10.DiskPacked
public import DiskCovering.N29.Lower.B16.K10.DiskRootThreePacked
meta import DiskCovering.N29.Lower.B16.K10.DiskPacked
meta import DiskCovering.N29.Lower.B16.K10.DiskRootThreePacked

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk
open Geometry.Basic (length)

def selectedBranch (s : Complex) (k i : ℕ) : Bool :=
  match (branches s)[i]? with
  | none => false
  | some f => packedSearch (insert f s) k

theorem search_of_selected {s : Complex} {k : ℕ}
    (proved : ∀ i < (branches s).length, selectedBranch s k i = true) :
    search s (k+1) = true := by
  rw [search]
  refine Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mpr ?_))
  intro f hf
  obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp hf
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp read
  have hit := proved i bound
  unfold selectedBranch at hit
  rw [read, ←search_eq_packed] at hit
  exact hit

def boundedBranch (s : Complex) (k i : Nat) : Bool :=
  if i < (branches s).length then selectedBranch s k i else true

attribute [local irreducible] branches search in
theorem search_from_bounded {s : Complex} {k n : ℕ}
    (width : (branches s).length ≤ n)
    (proved : ∀ i : Fin n, boundedBranch s k i.val = true) : search s (k+1) = true :=
  search_of_selected fun i hi => by
    have pass := proved ⟨i,hi.trans_le width⟩
    unfold boundedBranch at pass
    rw [ite_eq_left hi] at pass
    exact pass

private theorem selected_eq_read {s : Complex} {f : Face} {k i : ℕ}
    (read : (branches s)[i]? = some f) :
    selectedBranch s k i = packedSearch (insert f s) k := by
  unfold selectedBranch
  rw [read]

attribute [local irreducible] branches search in
theorem boundedBranch_of_child {s : Complex} {f : Face} {k i : ℕ}
    (read : (branches s)[i]? = some f) (child : search (insert f s) k = true) :
    boundedBranch s k i = true := by
  have bound := (List.getElem?_eq_some_iff.mp read).1
  calc
    boundedBranch s k i = selectedBranch s k i := ite_eq_left bound
    _ = packedSearch (insert f s) k := selected_eq_read read
    _ = true := congrFun (congrFun search_eq_packed (insert f s)) k ▸ child

theorem branches_subset_pool {s : Complex} {f : Face} (hf : f ∈ branches s) : f ∈ pool := by
  unfold branches at hf
  cases h : (forced s).head? with
  | some t =>
    rw [h] at hf
    dsimp only [selectBranch] at hf
    by_cases hm : t ∈ choices s
    · rw [ite_eq_left hm, List.mem_singleton] at hf
      subst hf
      exact (List.mem_filter.mp hm).1
    · rw [ite_eq_right hm] at hf
      cases hf
  | none =>
    rw [h] at hf
    dsimp only [selectBranch] at hf
    suffices hall : ∀ (a : List Face) (rs : List (List Face)),
        (∀ x ∈ a, x ∈ pool) → (∀ r ∈ rs, ∀ x ∈ r, x ∈ pool) →
        ∀ x ∈ minimumBranch a rs, x ∈ pool by
      refine hall (choices s) _ (fun x hx => (List.mem_filter.mp hx).1) ?_ f hf
      intro r hr x hx
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr
      exact (List.mem_filter.mp (List.mem_filter.mp hx).1).1
    intro a rs ha hrs
    induction rs generalizing a with
    | nil => exact ha
    | cons r rs' ih =>
      simp only [minimumBranch, List.foldl_cons]
      split
      · exact ih r (hrs r (by simp)) (fun r' hr' => hrs r' (by simp [hr']))
      · exact ih a ha (fun r' hr' => hrs r' (by simp [hr']))

def fastSelectedBranch (s : Complex) (k i : ℕ) : Bool :=
  match (branches s)[i]? with
  | none => false
  | some f => RootThreePacked.fastSearch (insert f s) k

def fastBoundedBranch (s : Complex) (k i : Nat) : Bool :=
  if i < (branches s).length then fastSelectedBranch s k i else true

theorem search_of_fastSelected {s : Complex} (hsub : ∀ g ∈ s, g ∈ pool) {k : ℕ}
    (proved : ∀ i < (branches s).length, fastSelectedBranch s k i = true) :
    search s (k + 1) = true := by
  rw [search]
  refine Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mpr ?_))
  intro f hf
  obtain ⟨i, read⟩ := List.mem_iff_getElem?.mp hf
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp read
  have hit := proved i bound
  unfold fastSelectedBranch at hit
  rw [read] at hit
  have hmem : f ∈ branches s := List.mem_of_getElem? read
  have hsub' : ∀ g ∈ insert f s, g ∈ pool := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hgs
    · exact branches_subset_pool hmem
    · exact hsub g hgs
  exact RootThreePacked.fastSearch_sound hsub' k hit

theorem search_from_fastBounded {s : Complex} {k n : ℕ}
    (width : (branches s).length ≤ n) (hsub : ∀ g ∈ s, g ∈ pool)
    (proved : ∀ i : Fin n, fastBoundedBranch s k i.val = true) : search s (k + 1) = true :=
  search_of_fastSelected hsub fun i hi => by
    have pass := proved ⟨i, hi.trans_le width⟩
    unfold fastBoundedBranch at pass
    rw [ite_eq_left hi] at pass
    exact pass

theorem search_from_fastBounded_tail {s : Complex} {f₀ : Face} {k n : ℕ}
    (read0 : (branches s)[0]? = some f₀)
    (width : (branches s).length ≤ n + 1) (hsub : ∀ g ∈ s, g ∈ pool)
    (first : search (insert f₀ s) k = true)
    (rest : ∀ i : Fin n, fastBoundedBranch s k (i.val + 1) = true) :
    search s (k + 1) = true := by
  rw [search]
  refine Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mpr ?_))
  intro f hf
  obtain ⟨i, read⟩ := List.mem_iff_getElem?.mp hf
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp read
  cases i with
  | zero =>
    rw [read0] at read
    cases read
    exact first
  | succ m =>
    have hm : m < n := by omega
    have pass := rest ⟨m, hm⟩
    unfold fastBoundedBranch at pass
    rw [ite_eq_left bound] at pass
    unfold fastSelectedBranch at pass
    rw [read] at pass
    have hmem : f ∈ branches s := List.mem_of_getElem? read
    have hsub' : ∀ g ∈ insert f s, g ∈ pool := by
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hgs
      · exact branches_subset_pool hmem
      · exact hsub g hgs
    exact RootThreePacked.fastSearch_sound hsub' k pass

end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk

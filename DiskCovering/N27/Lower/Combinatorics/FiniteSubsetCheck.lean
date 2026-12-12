module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic

@[expose] public section

/-! A universal finite-subset checker that does not first materialize the
whole family of subsets.  The selected set is passed down one inclusion
or omission branch at a time.  Its semantic consumer quantifies over every
subset of the original finite pool of the prescribed cardinality. -/
namespace DiskCovering.N27.Lower.Combinatorics.FiniteSubsetCheck

variable {α : Type*} [DecidableEq α]

def walk (test : Finset α → Bool) : List α → Nat → Finset α → Bool
  | _, 0, selected => test selected
  | [], _ + 1, _ => true
  | a :: rest, k + 1, selected =>
      walk test rest (k + 1) selected && walk test rest k (insert a selected)

theorem walk_sound (test : Finset α → Bool) (xs : List α)
    (k : Nat) (selected A : Finset α)
    (h : walk test xs k selected = true)
    (hA : A ⊆ xs.toFinset) (hcard : A.card = k) :
    test (selected ∪ A) = true := by
  induction xs generalizing k selected A with
  | nil =>
      have hzero : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
        intro a ha
        simpa using hA ha)
      subst A
      obtain rfl : k = 0 := by simpa only [Finset.card_empty] using hcard.symm
      simpa only [walk, Finset.union_empty] using h
  | cons a xs ih =>
      cases k with
      | zero =>
          have hzero : A = ∅ := Finset.card_eq_zero.mp hcard
          subst A
          simpa only [walk, Finset.union_empty] using h
      | succ k =>
          have hh : walk test xs (k + 1) selected = true ∧
              walk test xs k (insert a selected) = true := Bool.and_eq_true_iff.mp h
          by_cases ha : a ∈ A
          · have hsub : A.erase a ⊆ xs.toFinset := by
              intro x hx
              have hmem : x = a ∨ x ∈ xs.toFinset := by
                simpa only [List.toFinset_cons, Finset.mem_insert] using
                  hA (Finset.mem_erase.mp hx).2
              exact hmem.resolve_left (Finset.mem_erase.mp hx).1
            have hc : (A.erase a).card = k := by
              rw [Finset.card_erase_of_mem ha]
              omega
            have ht := ih k (insert a selected) (A.erase a) hh.2 hsub hc
            have he : insert a selected ∪ A.erase a = selected ∪ A := by
              ext x
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
              by_cases hx : x = a
              · subst x; simp [ha]
              · simp [hx]
            rwa [he] at ht
          · have hsub : A ⊆ xs.toFinset := by
              intro x hx
              have hmem : x = a ∨ x ∈ xs.toFinset := by
                simpa only [List.toFinset_cons, Finset.mem_insert] using hA hx
              rcases hmem with rfl | hmem
              · exact False.elim (ha hx)
              · exact hmem
            exact ih (k + 1) selected A hh.1 hsub hcard

def checkList (pool : List α) (k : Nat) (test : Finset α → Bool) : Bool :=
  walk test pool k ∅

theorem soundList {poolList : List α} {pool A : Finset α} {k : Nat} {test : Finset α → Bool}
    (h : checkList poolList k test = true) (hsub : pool ⊆ poolList.toFinset)
    (hA : A ⊆ pool) (hcard : A.card = k) :
    test A = true := by
  have hh := walk_sound test poolList k ∅ A h (hA.trans hsub) hcard
  simpa only [Finset.empty_union] using hh

def subsetsOf : List α → List (Finset α)
  | [] => [∅]
  | a :: rest =>
      let sub := subsetsOf rest
      sub ++ sub.map (insert a)

theorem mem_subsetsOf (xs : List α) (N : Finset α) :
    N ∈ subsetsOf xs ↔ N ⊆ xs.toFinset := by
  induction xs generalizing N with
  | nil => simp [subsetsOf, Finset.subset_empty]
  | cons a rest ih =>
      simp only [subsetsOf, List.mem_append, List.mem_map, List.toFinset_cons]
      constructor
      · rintro (h | ⟨M, hM, rfl⟩)
        · exact ((ih N).mp h).trans (Finset.subset_insert _ _)
        · exact Finset.insert_subset_insert a ((ih M).mp hM)
      · intro hsub
        by_cases ha : a ∈ N
        · right
          refine ⟨N.erase a, (ih _).mpr ?_, Finset.insert_erase ha⟩
          intro x hx
          rcases Finset.mem_erase.mp hx with ⟨hne, hxN⟩
          exact (Finset.mem_insert.mp (hsub hxN)).resolve_left hne
        · left
          refine (ih _).mpr (fun x hx => ?_)
          exact (Finset.mem_insert.mp (hsub hx)).resolve_left (fun h => ha (h ▸ hx))



end DiskCovering.N27.Lower.Combinatorics.FiniteSubsetCheck

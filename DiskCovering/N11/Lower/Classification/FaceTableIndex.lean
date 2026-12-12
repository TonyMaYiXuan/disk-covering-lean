module

public import DiskCovering.N11.Lower.Classification.CensusTypes

@[expose] public section

/-! Finite face-list indexing for the N11 census. Lookup, selected positions,
and exact recovery are shared by the finite row transport checks and their
semantic proofs. An absent face has index equal to the list length. -/

namespace DiskCovering.N11.Lower.Classification.Frontier11



set_option maxRecDepth 100000
set_option maxHeartbeats 0

def indexOfFace (f : Face) : List Face → ℕ
  | [] => 0
  | g :: gs => if f = g then 0 else indexOfFace f gs + 1

def listGet? {α : Type} : List α → ℕ → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGet? xs n

def selectedIndicesList (xs fs : List Face) : List ℕ :=
  (List.range xs.length).filter fun k =>
    match listGet? xs k with
    | none => false
    | some f => decide (f ∈ fs)

theorem listGet?_some_lt {α : Type} (xs : List α) (n : ℕ) (a : α)
    (h : listGet? xs n = some a) : n < xs.length := by
  induction xs generalizing n with
  | nil => simp [listGet?] at h
  | cons x xs ih =>
      cases n with
      | zero => simp
      | succ n =>
          have hn : n < xs.length := ih n (by simpa [listGet?] using h)
          simp [hn]

theorem listGet?_mem {α : Type} (xs : List α) (n : ℕ) (a : α)
    (h : listGet? xs n = some a) : a ∈ xs := by
  induction xs generalizing n with
  | nil => simp [listGet?] at h
  | cons x xs ih =>
      cases n with
      | zero =>
          have hxa : x = a := by simpa [listGet?] using h
          simp [hxa]
      | succ n =>
          have htail : listGet? xs n = some a := by
            simpa [listGet?] using h
          exact List.mem_cons_of_mem x (ih n htail)

theorem list_toArray_get?_eq {α : Type} (xs : List α) (k : ℕ) :
    xs.toArray[k]? = listGet? xs k := by
  induction xs generalizing k with
  | nil => simp [listGet?]
  | cons x xs ih =>
      cases k with
      | zero => simp [listGet?]
      | succ k =>
          simpa [List.toArray, listGet?] using ih k

theorem selectedIndicesList_filterMap (xs fs : List Face) :
    (selectedIndicesList xs fs).filterMap (listGet? xs) =
      xs.filter (fun f => decide (f ∈ fs)) := by
  induction xs with
  | nil => simp [selectedIndicesList, listGet?]
  | cons x xs ih =>
      rw [selectedIndicesList, List.length_cons, List.range_succ_eq_map]
      simp only [List.filter_cons, List.filter_map, listGet?]
      by_cases hx : decide (x ∈ fs) = true
      · simpa [selectedIndicesList, hx, List.filterMap_map,
          Function.comp_def, listGet?] using ih
      · simpa [selectedIndicesList, hx, List.filterMap_map,
          Function.comp_def, listGet?] using ih

theorem indexOfFace_get?_of_mem (f : Face) :
    ∀ xs : List Face, f ∈ xs → listGet? xs (indexOfFace f xs) = some f := by
  intro xs
  induction xs with
  | nil => simp
  | cons g gs ih =>
      intro hmem
      by_cases hfg : f = g
      · subst g
        simp [indexOfFace, listGet?]
      · have htail : f ∈ gs := by
          simpa [hfg] using hmem
        have hget := ih htail
        simp [indexOfFace, listGet?, hfg, hget]

end DiskCovering.N11.Lower.Classification.Frontier11

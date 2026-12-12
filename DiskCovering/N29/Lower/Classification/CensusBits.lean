module

public import DiskCovering.Exact.Certificate.FiniteBitset

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.CensusBits

open Exact.Certificate.FiniteBitset

def pack {n : Nat} (p : Fin n → Bool) : Nat :=
  foldUnion Finset.univ fun i => if p i then 2^i.val else 0

theorem bit_pack {n : Nat} (p : Fin n → Bool) (j : Nat) :
    (pack p).testBit j = if h : j < n then p ⟨j,h⟩ else false := by
  have bits : (pack p).testBit j = true ↔ ∃ i : Fin n, p i = true ∧ i.val = j := by
    rw [pack, foldUnion, testBit_fold_lor]
    simp only [Finset.mem_univ, true_and]
    apply exists_congr
    intro i
    cases p i <;> simp [Nat.testBit_two_pow]
  apply Bool.eq_iff_iff.mpr
  rw [bits]
  by_cases h : j < n
  · rw [dite_eq_left h]
    constructor
    · rintro ⟨i, hi, eq⟩
      exact (Fin.ext eq : i = ⟨j,h⟩) ▸ hi
    · exact fun hp => ⟨⟨j,h⟩,hp,rfl⟩
  · rw [dite_eq_right h]
    simp only [Bool.false_eq_true, iff_false]
    rintro ⟨i, _, rfl⟩
    exact h i.isLt

theorem bit_pack_fin {n : Nat} (p : Fin n → Bool) (i : Fin n) :
    (pack p).testBit i.val = p i := by rw [bit_pack, dite_eq_left i.isLt]

theorem subset_iff {n : Nat} (p q : Fin n → Bool) :
    pack p &&& pack q = pack p ↔ ∀ i, p i = true → q i = true := by
  constructor
  · intro h i hp
    have bit := congrArg (fun v : Nat => v.testBit i.val) h
    simpa only [Nat.testBit_and, bit_pack_fin, hp, Bool.true_and] using bit
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, bit_pack, bit_pack]
    by_cases inRange : j < n
    · simp only [dite_eq_left inRange]
      cases hp : p ⟨j,inRange⟩
      · simp only [Bool.false_and]
      · simp only [h _ hp, Bool.and_true]
    · simp only [dite_eq_right inRange, Bool.false_and]

theorem disjoint_iff {n : Nat} (p q : Fin n → Bool) :
    pack p &&& pack q = 0 ↔ ∀ i, p i = true → q i = false := by
  constructor
  · intro h i hp
    have bit := congrArg (fun v : Nat => v.testBit i.val) h
    simpa only [Nat.testBit_and, Nat.zero_testBit, bit_pack_fin, hp, Bool.true_and] using bit
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, bit_pack, bit_pack, Nat.zero_testBit]
    by_cases inRange : j < n
    · simp only [dite_eq_left inRange]
      cases hp : p ⟨j,inRange⟩
      · simp only [Bool.false_and]
      · simp only [h _ hp, Bool.and_false]
    · simp only [dite_eq_right inRange, Bool.false_and]

/-- Scan the debt rows in their original order and stop at the first empty minimum. -/
def shortest {A B : Type} (row : A → List B) : List B → Nat → List A → List B
  | best, _, [] => best
  | best, size, i::is =>
    if size = 0 then best else
      let next := row i
      let length := next.length
      if length < size then shortest row next length is else shortest row best size is

private theorem empty_minimum {B : Type} (rows : List (List B)) :
    rows.foldl (fun a b => if b.length < a.length then b else a) [] = [] := by
  induction rows with
  | nil => rfl
  | cons b bs ih => simp only [List.foldl_cons, List.length_nil, Nat.not_lt_zero, ite_false, ih]

theorem shortest_eq_fold {A B : Type} (row : A → List B) (best : List B) (is : List A) :
    shortest row best best.length is =
      (is.map row).foldl (fun a b => if b.length < a.length then b else a) best := by
  induction is generalizing best with
  | nil => rfl
  | cons i is ih =>
    simp only [shortest, List.map_cons, List.foldl_cons]
    by_cases empty : best.length = 0
    · have nil : best = [] := List.length_eq_zero_iff.mp empty
      subst best
      simp only [List.length_nil, Nat.not_lt_zero, ite_false, ite_true, empty_minimum]
    · rw [ite_eq_right empty]
      split <;> exact ih _

theorem shortest_of_head {A B : Type} (row : A → List B) (all : List B)
    (i : A) (is : List A) (sub : List.Sublist (row i) all) :
    shortest row (row i) (row i).length is =
      ((i::is).map row).foldl (fun a b => if b.length < a.length then b else a) all := by
  rw [shortest_eq_fold, List.map_cons, List.foldl_cons]
  by_cases smaller : (row i).length < all.length
  · rw [ite_eq_left smaller]
  · rw [ite_eq_right smaller, sub.eq_of_length_le (Nat.le_of_not_gt smaller)]

def selectRows {A B : Type} (available : Thunk (List B)) (row : A → List B) :
    List A → List B
  | [] => available.get
  | i::is =>
    let first := row i
    shortest row first first.length is

theorem selectRows_eq {A B : Type} (available : Thunk (List B)) (row : A → List B)
    (rows : List A) (sublist : ∀ i, List.Sublist (row i) available.get) :
    selectRows available row rows =
      (rows.map row).foldl (fun a b => if b.length < a.length then b else a) available.get := by
  cases rows with
  | nil => rfl
  | cons i is => exact shortest_of_head row available.get i is (sublist i)

end DiskCovering.N29.Lower.Classification.CensusBits

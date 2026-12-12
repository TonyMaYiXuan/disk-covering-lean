module

public import DiskCovering.N29.Lower.Candidate.FlowSparseSeed
public import DiskCovering.N29.Lower.Candidate.FlowRestoreStencil

@[expose] public section

/-! Restore the original colex rows from the sparsely assembled seed.
Each stage reads its predecessor's immutable packed integer table. -/
namespace DiskCovering.N29.Lower.Candidate.FlowRoot.Colex

open DiskCovering.N29.Lower.Candidate.FlowVariance
open scoped BigOperators

def restoreAtTuple (j : Anchor) (old : Slot → ℤ) (s : Slot) (t : Fin 6 → Anchor) : ℤ :=
  let copies := (occurrences t j).card
  if copies = 0 then old s
  else (∑ k ∈ Finset.range copies, (binom copies (k + 1) : ℤ) *
    old (slotOfIndex (tupleIndex (replaceCopies t j (firstCopies t j (k + 1)))))) + old s

def restoreAt (j : Anchor) (old : Slot → ℤ) (s : Slot) : ℤ :=
  restoreAtTuple j old s (tuple s)

set_option maxRecDepth 4096 in
private theorem restoreAt_eq_sum (j : Anchor) (old : Slot → ℤ) (s : Slot) :
    restoreAt j old s = ∑ k ∈ Finset.range ((occurrences (tuple s) j).card + 1),
      (binom (occurrences (tuple s) j).card k : ℤ) *
        old (slotOfIndex (tupleIndex (replaceCopies (tuple s) j (firstCopies (tuple s) j k)))) := by
  have unchanged : replaceCopies (tuple s) j (firstCopies (tuple s) j 0) = tuple s := by
    funext i
    simp [replaceCopies, firstCopies]
  have sameSlot : slotOfIndex (tupleIndex (tuple s)) = s := slotOfIndex_index s
  rw [Finset.sum_range_succ', binom_eq _ 0, Nat.choose_zero_right, Nat.cast_one, one_mul, unchanged, sameSlot]
  by_cases empty : (occurrences (tuple s) j).card = 0
  · simp only [restoreAt, restoreAtTuple, empty, ite_eq_left, Finset.range_zero, Finset.sum_empty, zero_add]
  · simp only [restoreAt, restoreAtTuple, ite_eq_right empty]

set_option maxRecDepth 4096 in
theorem restoreAt_eq (j : Anchor) (positive : 0 < j.val) (old : Slot → ℤ)
    (agrees : ∀ s, old s = stageRow j.val (tuple s)) (s : Slot) :
    restoreAt j old s = stageRow (j.val + 1) (tuple s) := by
  refine Eq.trans ?_ (stageRow_restore (tuple s) j positive).symm
  rw [restoreAt_eq_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [binom_eq, agrees, nsmul_eq_mul]
  apply congrArg (fun value : ℤ => ((occurrences (tuple s) j).card.choose k : ℤ) * value)
  exact stageRow_eq_of_tupleIndex_eq j.val (index_slotOfIndex _)

@[noinline] def restoreStage (j : Anchor) (old : Vector ℤ 74613) : Vector ℤ 74613 :=
  Vector.ofFn (restoreAt j old.get)

def restoreUpTo (modes : List Active) : ℕ → Vector ℤ 74613
  | 0 => seedRows modes
  | j + 1 => if h : j + 1 < 17 then restoreStage ⟨j + 1,h⟩ (restoreUpTo modes j)
    else restoreUpTo modes j

private theorem restoreUpTo_get (n : ℕ) (within : n < 17) (s : Slot) :
    (restoreUpTo (List.finRange 9452) n).get s = stageRow (n + 1) (tuple s) := by
  induction n generalizing s with
  | zero => exact complete_seedRows_get s
  | succ n ih =>
    simp only [restoreUpTo, dite_eq_left within, restoreStage, Exact.Certificate.FiniteTable.vector_get_ofFn]
    exact restoreAt_eq ⟨n + 1, within⟩ (by simp) _ (ih (by omega)) s

/-- Packed coefficients of the selected modes, after sparse seeding and exact restoration. -/
def sparseRows (modes : List Active) : Vector ℤ 74613 := restoreUpTo modes 16

private theorem sum_range_list (n : Nat) (f : Nat → Int) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, Finset.sum_range_succ, ih]

private theorem foldl_add_from (xs : List Int) (base : Int) :
    xs.foldl (· + ·) base = base + xs.sum := by
  induction xs generalizing base with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, ih, List.sum_cons, add_assoc]

private theorem foldRestore_agrees {n : Nat} (old : Vector Int n) (s : Fin n)
    (copies : Nat) (address : Nat → Fin n) (weight : Nat → Nat) :
    ((List.range copies).map fun k => ((address k).val, weight k)).foldl
        (fun value (i,w) => value + w * old.toArray.getD i 0) (old.toArray.getD s.val 0) =
      old.get s + ∑ k ∈ Finset.range copies, (weight k : Int) * old.get (address k) := by
  have get (i : Fin n) : old.toArray.getD i.val 0 = old.get i :=
    (Array.getElem_eq_getD 0).symm
  rw [List.foldl_map, get]
  change ((List.range copies).foldl (fun acc k =>
    acc + (weight k : Int) * old.toArray.getD (address k).val 0) (old.get s)) = _
  simp only [get]
  rw [← List.foldl_map, foldl_add_from, sum_range_list]

private theorem integerRestoreRow_eq (j : Fin 16) (old : Vector Int 74613) (s : Slot) :
    DiskCovering.N29.Lower.Candidate.FlowIntegerRows.restoreRow (DiskCovering.N29.Lower.Candidate.FlowIntegerRows.anchorRows.getD s.val #[]) old.toArray
        j.succ.val s.val = restoreAt j.succ old.get s := by
  rw [DiskCovering.N29.Lower.Candidate.FlowIntegerRows.restoreRow, integerRestoreTerms j s, physicalRestoreTerms]
  refine (foldRestore_agrees old s _ _ _).trans ?_
  unfold restoreAt restoreAtTuple
  by_cases empty : (occurrences (tuple s) j.succ).card = 0
  · simp only [empty, Finset.range_zero, Finset.sum_empty, add_zero, ite_eq_left]
  · rw [ite_eq_right empty, add_comm]

private theorem range_map_eq_vector {n : Nat} (f : Nat → Int) (g : Fin n → Int)
    (agree : ∀ i : Fin n, f i.val = g i) :
    (Array.range n).map f = (Vector.ofFn g).toArray := by
  apply Array.ext
  · simp
  · intro i h₁ h₂
    have hi : i < n := by simpa using h₁
    simp only [Array.getElem_map, Array.getElem_range, Vector.toArray_ofFn, Array.getElem_ofFn]
    exact agree ⟨i,hi⟩

private theorem integerRestoreStage_eq (j : Fin 16) (old : Vector Int 74613) :
    DiskCovering.N29.Lower.Candidate.FlowIntegerRows.restore old.toArray j.succ.val = (restoreStage j.succ old).toArray :=
  range_map_eq_vector _ _ (integerRestoreRow_eq j old)

private theorem integerStages_eq (modes : List Active) (n : Nat) :
    DiskCovering.N29.Lower.Candidate.FlowIntegerRows.restoreStages (DiskCovering.N29.Lower.Candidate.FlowIntegerRows.seed (modes.map Fin.val)) n =
      (restoreUpTo modes n).toArray := by
  induction n with
  | zero => exact integerSeed_eq modes
  | succ n ih =>
    simp only [DiskCovering.N29.Lower.Candidate.FlowIntegerRows.restoreStages, restoreUpTo, ih]
    split
    · exact integerRestoreStage_eq ⟨n, by omega⟩ (restoreUpTo modes n)
    · rfl

set_option maxRecDepth 4096 in
theorem integerRows_eq (modes : List Active) :
    DiskCovering.N29.Lower.Candidate.FlowIntegerRows.assemble (modes.map Fin.val) = (sparseRows modes).toArray :=
  integerStages_eq modes 16


def sparseRowsExecutable (modes : List Active) : Vector Int 74613 :=
  ⟨DiskCovering.N29.Lower.Candidate.FlowIntegerRows.assemble (modes.map Fin.val), by rw [integerRows_eq]; simp⟩

@[csimp] theorem sparseRows_eq_executable : sparseRows = sparseRowsExecutable := by
  funext modes
  apply Vector.toArray_inj.mp
  exact (integerRows_eq modes).symm

theorem sparseRows_get (s : Slot) : (sparseRows (List.finRange 9452)).get s = integerRow (tuple s) := by
  rw [sparseRows, restoreUpTo_get 16 (by decide), stageRow_eq_integerRow]

end DiskCovering.N29.Lower.Candidate.FlowRoot.Colex

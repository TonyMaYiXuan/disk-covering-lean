module

public import Mathlib.Data.Finset.Fold
public import Mathlib.Tactic

@[expose] public section

/-! Computable linear-time Boolean universal and existential checks over a `Finset`.

Unlike `decide (∀ x ∈ s, ...)`, which resolves to `Fintype.decidableForallFintype`
whenever `[Fintype α]` is in scope and enumerates the entire ambient type `α`,
`Finset.checkAll` and `Finset.checkAny` fold directly over the elements of `s`.
-/
namespace DiskCovering.Exact.Certificate.FinsetCheck

def _root_.Finset.checkAll {α : Type*} (s : Finset α) (p : α → Bool) : Bool :=
  s.fold Bool.and true p

@[simp] theorem _root_.Finset.checkAll_eq_true {α : Type*} (s : Finset α) (p : α → Bool) :
    s.checkAll p = true ↔ ∀ x ∈ s, p x = true := by
  classical
  unfold Finset.checkAll
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.fold_insert ha, Bool.and_eq_true, Finset.mem_insert, forall_eq_or_imp, ih]

def _root_.Finset.checkAny {α : Type*} (s : Finset α) (p : α → Bool) : Bool :=
  s.fold Bool.or false p

@[simp] theorem _root_.Finset.checkAny_eq_true {α : Type*} (s : Finset α) (p : α → Bool) :
    s.checkAny p = true ↔ ∃ x ∈ s, p x = true := by
  classical
  unfold Finset.checkAny
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.fold_insert ha, Bool.or_eq_true, Finset.mem_insert, exists_eq_or_imp, ih]


end DiskCovering.Exact.Certificate.FinsetCheck

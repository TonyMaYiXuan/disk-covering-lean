module

public import DiskCovering.N16.Lower.Classification.PairIncidence
public import DiskCovering.N16.Lower.Classification.Graph

@[expose] public section

/-! The simple owner cycle binds boundary ties to unique unordered edges. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

private theorem cyclicSuccessor_val {B : ℕ} (hB : 0 < B) (i : Fin B) :
    (cyclicSuccessor hB i).val = if i.val + 1 < B then i.val + 1 else 0 := by
  by_cases h : i.val + 1 < B
  · simp [cyclicSuccessor, h, Nat.mod_eq_of_lt h]
  · have heq : i.val + 1 = B := by have := i.isLt; omega
    simp [cyclicSuccessor, heq]

private theorem cyclicSuccessor_ne_self {B : ℕ} (hB : 3 ≤ B)
    (i : Fin B) : cyclicSuccessor (by omega) i ≠ i := by
  intro heq
  have hv := congrArg Fin.val heq
  rw [cyclicSuccessor_val] at hv
  split_ifs at hv <;> have := i.isLt <;> omega

private theorem cyclicSuccessor_twice_ne_self {B : ℕ} (hB : 3 ≤ B)
    (i : Fin B) : cyclicSuccessor (by omega) (cyclicSuccessor (by omega) i) ≠ i := by
  let hpos : 0 < B := by omega
  have hfirst := cyclicSuccessor_val hpos i
  have hsecond := cyclicSuccessor_val hpos (cyclicSuccessor hpos i)
  intro heq
  have hv := congrArg Fin.val heq
  change (cyclicSuccessor hpos (cyclicSuccessor hpos i)).val = i.val at hv
  by_cases hlast : i.val + 1 = B
  · have hf : (cyclicSuccessor hpos i).val = 0 := by
      rw [hfirst, ite_eq_right (by omega)]
    rw [hsecond, hf, ite_eq_left (by omega)] at hv
    omega
  · have hlt : i.val + 1 < B := by have := i.isLt; omega
    have hf : (cyclicSuccessor hpos i).val = i.val + 1 := by
      rw [hfirst, ite_eq_left hlt]
    by_cases hlast2 : i.val + 2 = B
    · rw [hsecond, hf, ite_eq_right (by omega)] at hv
      omega
    · rw [hsecond, hf, ite_eq_left (by have := i.isLt; omega)] at hv
      omega

/-- In a simple cyclic list of length at least three, no unordered adjacent
pair appears twice. -/
theorem cyclic_owner_edge_unique {B : ℕ} {α : Type*} [DecidableEq α]
    (hB : 3 ≤ B) (owner : Fin B → α) (hinj : Function.Injective owner)
    (a b : Fin B)
    (heq : ({owner a, owner (cyclicSuccessor (by omega) a)} : Finset α) =
      {owner b, owner (cyclicSuccessor (by omega) b)}) : a = b := by
  have ha : owner a ∈
      ({owner b, owner (cyclicSuccessor (by omega) b)} : Finset α) := by
    rw [← heq]
    simp
  have hn : owner (cyclicSuccessor (by omega) a) ∈
      ({owner b, owner (cyclicSuccessor (by omega) b)} : Finset α) := by
    rw [← heq]
    simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hn
  rcases ha with hab | hab
  · exact hinj hab
  · have hi : a = cyclicSuccessor (by omega) b := hinj hab
    rcases hn with hnb | hnb
    · have hnext : cyclicSuccessor (by omega) a = b := hinj hnb
      have hcycle : cyclicSuccessor (by omega) (cyclicSuccessor (by omega) a) = a := by
        rw [hnext, ← hi]
      exact False.elim (cyclicSuccessor_twice_ne_self hB a hcycle)
    · have hnext : cyclicSuccessor (by omega) a = a := (hinj hnb).trans hi.symm
      exact False.elim (cyclicSuccessor_ne_self hB a hnext)

end DiskCovering.N16.Lower.Classification

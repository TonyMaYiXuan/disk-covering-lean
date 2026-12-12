module

public import Mathlib.Tactic

@[expose] public section

/-! Batched finite checks with an explicit proof that every original index
is retained. Padding beyond `n` is ignored only after testing the bound;
every actual `Fin n` index is covered by `all_of_blocks`. -/

namespace DiskCovering.Exact.Certificate.FiniteRangeCheck

def check {n : ℕ} (f : Fin n → Bool) (start count : ℕ) : Bool :=
  (List.range count).all fun k =>
    if h : start+k < n then f ⟨start+k,h⟩ else true

/-- The batched checker has exactly the original pointwise semantics on its
intersection with the finite domain; it introduces no new predicate. -/
theorem check_eq_true {n : ℕ} (f : Fin n → Bool) (start count : ℕ) :
    check f start count = true ↔
      ∀ i : Fin n, start ≤ i.val → i.val < start+count → f i = true := by
  constructor
  · intro h i hlo hhi
    change (List.range count).all (fun k =>
      if h : start+k < n then f ⟨start+k,h⟩ else true) = true at h
    have hk : i.val-start ∈ List.range count := List.mem_range.mpr (by omega)
    have he : start+(i.val-start) = i.val := by omega
    have hh := List.all_eq_true.mp h (i.val-start) hk
    simpa only [he, dite_eq_left i.isLt] using hh
  · intro h
    change (List.range count).all (fun k =>
      if h : start+k < n then f ⟨start+k,h⟩ else true) = true
    apply List.all_eq_true.mpr
    intro k hk
    have hk' := List.mem_range.mp hk
    by_cases hn : start+k < n
    · rw [dite_eq_left hn]
      apply h ⟨start+k,hn⟩
      · change start ≤ start + k
        omega
      · change start + k < start + count
        omega
    · simp only [dite_eq_right hn]

theorem sound {n : ℕ} {f : Fin n → Bool} {start count : ℕ}
    (h : check f start count = true) (i : Fin n)
    (hlo : start ≤ i.val) (hhi : i.val < start+count) : f i = true :=
  (check_eq_true f start count).mp h i hlo hhi

/-- Fixed-width checks cover the complete original finite domain whenever
their last endpoint is at least `n`. The quotient selects one checked block,
and the remainder proves membership without enumerating all `Fin n`. -/
theorem all_of_blocks {n : ℕ} (f : Fin n → Bool) (width blocks : ℕ)
    (hwidth : 0 < width) (hcover : n ≤ blocks*width)
    (hblocks : ∀ b : Fin blocks, check f (b.val*width) width = true) :
    ∀ i : Fin n, f i = true := by
  intro i
  have hmod : i.val % width < width := Nat.mod_lt _ hwidth
  have hdecomp : i.val = (i.val/width)*width+i.val%width := by
    simpa only [Nat.mul_comm, Nat.add_comm] using (Nat.mod_add_div i.val width).symm
  have hb : i.val/width < blocks := by
    by_contra h
    have hq : blocks ≤ i.val/width := by omega
    have hm : blocks*width ≤ (i.val/width)*width := Nat.mul_le_mul_right width hq
    have hi := i.isLt
    omega
  let b : Fin blocks := ⟨i.val/width,hb⟩
  exact sound (hblocks b) i (by dsimp [b]; omega) (by dsimp [b]; omega)

end DiskCovering.Exact.Certificate.FiniteRangeCheck

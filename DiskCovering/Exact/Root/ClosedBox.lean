module

public import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.Exact.Root

structure ClosedBox (n : ℕ) where
  lower : Fin n → ℝ
  upper : Fin n → ℝ

@[ext] theorem ClosedBox.ext {n : ℕ} {a b : ClosedBox n}
    (hlower : a.lower = b.lower) (hupper : a.upper = b.upper) : a = b := by
  cases a
  cases b
  simp_all

def ClosedBox.Contains {n : ℕ} (b : ClosedBox n) (x : Fin n → ℝ) : Prop :=
  ∀ i, b.lower i ≤ x i ∧ x i ≤ b.upper i

def ClosedBox.left {n : ℕ} (b : ClosedBox n) (axis : Fin n) (cut : ℝ) : ClosedBox n :=
  ⟨b.lower, Function.update b.upper axis cut⟩

def ClosedBox.right {n : ℕ} (b : ClosedBox n) (axis : Fin n) (cut : ℝ) : ClosedBox n :=
  ⟨Function.update b.lower axis cut, b.upper⟩

/-- Both children are closed. Points on the split plane occur in both children.
This is the covering property required by the certificate forest. -/
theorem ClosedBox.split_covers {n : ℕ} (b : ClosedBox n) (axis : Fin n) (cut : ℝ)
    {x : Fin n → ℝ} (hx : b.Contains x) :
    (b.left axis cut).Contains x ∨ (b.right axis cut).Contains x := by
  by_cases h : x axis ≤ cut
  · left
    intro i
    by_cases hi : i = axis
    · subst i
      exact ⟨(hx axis).1, by simpa [ClosedBox.left] using h⟩
    · simpa [ClosedBox.left, Function.update_of_ne hi] using hx i
  · right
    intro i
    by_cases hi : i = axis
    · subst i
      exact ⟨by simpa [ClosedBox.right] using le_of_lt (lt_of_not_ge h), (hx axis).2⟩
    · simpa [ClosedBox.right, Function.update_of_ne hi] using hx i

theorem ClosedBox.empty_of_reversed {n : ℕ} (b : ClosedBox n) (i : Fin n)
    (h : b.upper i < b.lower i) : ¬ ∃ x, b.Contains x := by
  rintro ⟨x, hx⟩
  exact (not_lt_of_ge ((hx i).1.trans (hx i).2)) h

/-- Difference-matrix convention matches the offline certificate generator:
`x j - x i ≤ M i j`. -/
def DifferenceBounds {n : ℕ} (M : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ i j, x j - x i ≤ M i j

theorem difference_lower {n : ℕ} {b : ClosedBox n} {M : Fin n → Fin n → ℝ}
    {x : Fin n → ℝ} (hx : b.Contains x) (hm : DifferenceBounds M x) (i j : Fin n) :
    b.lower i - M j i ≤ x j := by
  have := hm j i
  have := (hx i).1
  linarith

theorem difference_upper {n : ℕ} {b : ClosedBox n} {M : Fin n → Fin n → ℝ}
    {x : Fin n → ℝ} (hx : b.Contains x) (hm : DifferenceBounds M x) (i j : Fin n) :
    x j ≤ b.upper i + M i j := by
  have := hm i j
  have := (hx i).2
  linarith

theorem difference_path {n : ℕ} {M : Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (hm : DifferenceBounds M x) (i j k : Fin n) :
    x k - x i ≤ M i j + M j k := by
  have := hm i j
  have := hm j k
  linarith

theorem difference_negative_cycle {n : ℕ} {M : Fin n → Fin n → ℝ}
    {x : Fin n → ℝ} (hm : DifferenceBounds M x) (i : Fin n) : ¬ M i i < 0 := by
  have := hm i i
  linarith

end DiskCovering.Exact.Root

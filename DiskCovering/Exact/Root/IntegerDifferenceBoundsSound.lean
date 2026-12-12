module

public import DiskCovering.Exact.Root.IntegerDifferenceBounds
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace DiskCovering.Exact.Root.IntegerDifferenceBounds

/-- Each integer entry is an upper bound on the same real difference. -/
def Matrix.Contains {n : Nat} (M : Matrix n) (x : Fin n → ℝ) : Prop :=
  ∀ i j, x j - x i ≤ (M i j : ℝ)

/-- A negative circuit cannot remove any real solution; otherwise both old
paths and paths using the inserted edge remain valid upper bounds. -/
theorem step_preserves {n : Nat} (M : Matrix n) (e : Edge n)
    {x : Fin n → ℝ} (hm : M.Contains x)
    (he : x e.target - x e.source ≤ (e.weight : ℝ)) :
    ∃ next, step M e = some next ∧ next.Contains x := by
  have hnon : ¬e.weight + M e.target e.source < 0 := by
    intro h
    have hn : (e.weight : ℝ) + (M e.target e.source : ℝ) < 0 := by exact_mod_cast h
    have hp := hm e.target e.source
    linarith
  by_cases hshort : M e.source e.target ≤ e.weight
  · exact ⟨M, by simp [step, hnon, hshort], hm⟩
  · refine ⟨cache (fun i j =>
        min (M i j) (M i e.source + e.weight + M e.target j)),
      by simp [step, hnon, hshort], ?_⟩
    rw [cache_eq]
    intro i j
    have hp := hm i e.source
    have hq := hm e.target j
    have hsum : x j - x i ≤ ((M i e.source + e.weight + M e.target j : Int) : ℝ) := by
      push_cast
      linarith
    rcases le_total (M i j) (M i e.source + e.weight + M e.target j) with h | h
    · simpa only [min_eq_left h] using hm i j
    · simpa only [min_eq_right h] using hsum

theorem close_preserves {n : Nat} (es : List (Edge n))
    (M : Matrix n) {x : Fin n → ℝ} (hm : M.Contains x)
    (he : ∀ e ∈ es, x e.target - x e.source ≤ (e.weight : ℝ)) :
    ∃ next, close es M = some next ∧ next.Contains x := by
  induction es generalizing M with
  | nil => exact ⟨M, rfl, hm⟩
  | cons e es ih =>
      obtain ⟨middle, hstep, hmiddle⟩ := step_preserves M e hm (he e (by simp))
      obtain ⟨last, hlast, hbound⟩ := ih middle hmiddle (fun a ha => he a (by simp [ha]))
      refine ⟨last, ?_, hbound⟩
      change (step M e).bind (close es) = some last
      rw [hstep]
      exact hlast

end DiskCovering.Exact.Root.IntegerDifferenceBounds

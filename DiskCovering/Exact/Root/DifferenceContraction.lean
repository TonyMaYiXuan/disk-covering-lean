module

public import DiskCovering.Exact.Root.ClosedBox

@[expose] public section

namespace DiskCovering.Exact.Root

/-- Finite numerical conditions for tightening a box under difference bounds.
Every new endpoint is justified by an old endpoint or one difference bound.
There is no quantified real point or containment conclusion in this premise. -/
def ClosedBox.DifferenceRefines {n : ℕ} (raw tightened : ClosedBox n)
    (M : Fin n → Fin n → ℝ) : Prop :=
  ∀ j,
    (tightened.lower j ≤ raw.lower j ∨
      ∃ i, tightened.lower j ≤ raw.lower i - M j i) ∧
    (raw.upper j ≤ tightened.upper j ∨
      ∃ i, raw.upper i + M i j ≤ tightened.upper j)

/-- One semantic proof handles every finite endpoint certificate. -/
theorem ClosedBox.contains_of_differenceRefines {n : ℕ}
    {raw tightened : ClosedBox n} {M : Fin n → Fin n → ℝ}
    (h : raw.DifferenceRefines tightened M) {x : Fin n → ℝ}
    (hx : raw.Contains x) (hm : DifferenceBounds M x) : tightened.Contains x := by
  intro j
  obtain ⟨hl, hu⟩ := h j
  constructor
  · rcases hl with hl | ⟨i, hl⟩
    · exact hl.trans (hx j).1
    · exact hl.trans (difference_lower hx hm i j)
  · rcases hu with hu | ⟨i, hu⟩
    · exact (hx j).2.trans hu
    · exact (difference_upper hx hm i j).trans hu


end DiskCovering.Exact.Root

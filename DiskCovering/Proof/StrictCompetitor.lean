module

public import DiskCovering.Basic

@[expose] public section

namespace DiskCovering.Proof

/-- Exclude every strict competitor for the original covering predicate. -/
def NoStrictCover (n : ℕ) (R : ℝ) : Prop :=
  ∀ (c : Fin n → Point) (r : ℝ), covers n c r → r < R → False

theorem lower_bound_of_no_strict_cover {n : ℕ} {R : ℝ}
    (h : NoStrictCover n R) {r : ℝ} (hr : feasible n r) : R ≤ r := by
  obtain ⟨c, hc⟩ := hr
  exact le_of_not_gt (h c r hc)

end DiskCovering.Proof

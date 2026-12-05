module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Hom

@[expose] public section

namespace DiskCovering

abbrev Point := ℝ × ℝ

def sqDist (p q : Point) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

def inUnitDisk (p : Point) : Prop :=
  sqDist p (0, 0) ≤ 1

def covers (n : ℕ) (centers : Fin n → Point) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ p, inUnitDisk p → ∃ i, sqDist p (centers i) ≤ r ^ 2

def feasible (n : ℕ) (r : ℝ) : Prop :=
  ∃ centers : Fin n → Point, covers n centers r

noncomputable def optimalRadius (n : ℕ) : ℝ :=
  sInf {r : ℝ | feasible n r}

theorem feasible_nonneg {n : ℕ} {r : ℝ} (h : feasible n r) : 0 ≤ r :=
  h.choose_spec.1

theorem feasible_bddBelow (n : ℕ) : BddBelow {r : ℝ | feasible n r} :=
  ⟨0, fun _ h => feasible_nonneg h⟩

/-- The final interface: a construction and exclusion of all smaller radii suffice.
It does not assume existence or uniqueness of a minimizing configuration. -/
theorem optimalRadius_eq_of_feasible_of_lower_bound {n : ℕ} {r : ℝ}
    (upper : feasible n r) (lower : ∀ s, feasible n s → r ≤ s) :
    optimalRadius n = r := by
  apply le_antisymm
  · exact csInf_le (feasible_bddBelow n) upper
  · exact le_csInf ⟨r, upper⟩ lower

end DiskCovering

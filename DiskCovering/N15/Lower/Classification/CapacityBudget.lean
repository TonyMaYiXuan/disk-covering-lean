module

public import DiskCovering.N15.Lower.Classification.CapacityValues

@[expose] public section

/-!
The complete small-cycle arithmetic, separated from the continuous producer.

`CycleBudget` records exactly the five numerical consequences that the
direction-covering and F/G aggregation argument must supply for a real
supported cycle.  No inhabitant of this structure is postulated.  In
particular this file does not turn the written supported-cycle theorem into
an axiom or treat a finite count check as a proof of that theorem.
-/

namespace DiskCovering.N15.Lower.Classification

/-- Numerical consequences of the real responsibility/capacity budget.
`k` counts distinct vertices on one actual supported circle; `K` counts
distinct physical owners supporting its edges. -/
structure CycleBudget (B k K : ℕ) : Prop where
  two_owners : K ≤ 2 → (1 : ℝ) ≤ K * (48 / 125)
  triangle : B ≤ 12 → k = 3 → K = 3 → (1 : ℝ) ≤ 3 * (33 / 100)
  ten_three : B = 10 → K = 3 →
    (1 : ℝ) ≤ 3 * (219 / 1000) + ((k : ℝ) - 3) / 12
  ten_four : B = 10 → K = 4 →
    (1 : ℝ) ≤ 4 * (211 / 1000) + ((k : ℝ) - 4) / 12
  eleven_three : B = 11 → K = 3 →
    (1 : ℝ) ≤ 3 * (289 / 1000) + ((k : ℝ) - 3) / 12

theorem CycleBudget.three_le_owners {B k K : ℕ}
    (h : CycleBudget B k K) : 3 ≤ K := by
  by_contra! hn
  have hnNat : K ≤ 2 := by omega
  have hnReal : (K : ℝ) ≤ 2 := by exact_mod_cast hnNat
  have hh := h.two_owners hnNat
  nlinarith

/-- The five finite comparisons eliminate every possible smaller circle
and every repeated-guard branch.  The input count remains `B+I≤15` until
this proof establishes equality. -/
theorem small_core_counts {B I k K : ℕ}
    (hB : 10 ≤ B) (hbudget : B + I ≤ 15)
    (hk3 : 3 ≤ k) (hkI : k ≤ I) (hKk : K ≤ k)
    (h : CycleBudget B k K) :
    (B = 10 ∧ I = 5 ∧ k = 5 ∧ K = 5) ∨
      (B = 11 ∧ I = 4 ∧ k = 4 ∧ K = 4) := by
  have hK3 := h.three_le_owners
  have hB12 : B ≤ 12 := by omega
  have hk4 : 4 ≤ k := by
    by_contra! hn
    have he : k = 3 := by omega
    have hKe : K = 3 := by omega
    have hh := h.triangle hB12 he hKe
    norm_num at hh
  have hB11 : B ≤ 11 := by omega
  have hcases : B = 10 ∨ B = 11 := by omega
  rcases hcases with hb | hb
  · have hI5 : I ≤ 5 := by omega
    have hk5 : k ≤ 5 := by omega
    have hkEq : k = 5 := by
      by_contra hn
      have hkEq : k = 4 := by omega
      have hKcases : K = 3 ∨ K = 4 := by omega
      rcases hKcases with hK | hK
      · have hh := h.ten_three hb hK
        norm_num [hkEq] at hh
      · have hh := h.ten_four hb hK
        norm_num [hkEq] at hh
    have hIEq : I = 5 := by omega
    have hKEq : K = 5 := by
      by_contra hn
      have hKcases : K = 3 ∨ K = 4 := by omega
      rcases hKcases with hK | hK
      · have hh := h.ten_three hb hK
        norm_num [hkEq] at hh
      · have hh := h.ten_four hb hK
        norm_num [hkEq] at hh
    exact Or.inl ⟨hb, hIEq, hkEq, hKEq⟩
  · have hIEq : I = 4 := by omega
    have hkEq : k = 4 := by omega
    have hKEq : K = 4 := by
      by_contra hn
      have hK : K = 3 := by omega
      have hh := h.eleven_three hb hK
      norm_num [hkEq] at hh
    exact Or.inr ⟨hb, hIEq, hkEq, hKEq⟩

theorem exact_fifteen_and_distinct_guards {B I k K : ℕ}
    (hB : 10 ≤ B) (hbudget : B + I ≤ 15)
    (hk3 : 3 ≤ k) (hkI : k ≤ I) (hKk : K ≤ k)
    (h : CycleBudget B k K) :
    B + I = 15 ∧ k = I ∧ K = k ∧ (B = 10 ∨ B = 11) := by
  rcases small_core_counts hB hbudget hk3 hkI hKk h with
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> norm_num

end DiskCovering.N15.Lower.Classification

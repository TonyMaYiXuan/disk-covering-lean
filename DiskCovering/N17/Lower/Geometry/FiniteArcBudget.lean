module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

/-! A finite resource partition with two disjoint blocks.

The whole set is explicit.  Consequently neither an omitted resource nor
an overlap may be silently discarded.  There are no positivity assumptions
on individual resources: the complement is charged using only its upper
bound.  Geometric applications supply those bounds separately.
-/

namespace DiskCovering.N17.Lower.Geometry.FiniteArcBudget

open scoped BigOperators

/-- Sum two disjoint resource blocks and charge every remaining element
exactly once.  The cardinal correction uses real subtraction, not truncated
natural subtraction. -/
theorem two_blocks {α : Type*} [DecidableEq α]
    (whole s t : Finset α) (a : α → ℝ) (A U V : ℝ)
    (hs : s ⊆ whole) (ht : t ⊆ whole) (hdis : Disjoint s t)
    (hcap : ∀ i ∈ whole, a i ≤ A)
    (hleft : (∑ i ∈ s, a i) ≤ U) (hright : (∑ i ∈ t, a i) ≤ V) :
    (∑ i ∈ whole, a i) ≤ U + V +
      ((whole.card : ℝ) - (s.card : ℝ) - (t.card : ℝ)) * A := by
  let used := s ∪ t
  let rest := whole \ used
  have hused : used ⊆ whole := Finset.union_subset hs ht
  have hd : Disjoint used rest := by
    apply Finset.disjoint_left.mpr
    intro i hi hr
    exact (Finset.mem_sdiff.mp hr).2 hi
  have hu : used ∪ rest = whole := by
    ext i
    simp only [Finset.mem_union, rest, Finset.mem_sdiff]
    constructor
    · rintro (hi | hi)
      · exact hused hi
      · exact hi.1
    · intro hi
      by_cases hj : i ∈ used
      · exact Or.inl hj
      · exact Or.inr ⟨hi, hj⟩
  have hsplit : (∑ i ∈ whole, a i) =
      (∑ i ∈ s, a i) + (∑ i ∈ t, a i) + (∑ i ∈ rest, a i) := by
    rw [← hu, Finset.sum_union hd]
    change (∑ i ∈ s ∪ t, a i) + _ = _
    rw [Finset.sum_union hdis]
  have hc : (whole.card : ℝ) = (s.card : ℝ) +
      (t.card : ℝ) + (rest.card : ℝ) := by
    have h := Finset.card_union_of_disjoint hd
    rw [hu] at h
    dsimp only [used] at h
    rw [Finset.card_union_of_disjoint hdis] at h
    exact_mod_cast h
  have hr : (∑ i ∈ rest, a i) ≤ (rest.card : ℝ) * A := by
    calc
      _ ≤ ∑ _i ∈ rest, A := Finset.sum_le_sum (fun i hi =>
        hcap i (Finset.mem_sdiff.mp hi).1)
      _ = _ := by simp
  rw [hsplit, hc]
  nlinarith


end DiskCovering.N17.Lower.Geometry.FiniteArcBudget

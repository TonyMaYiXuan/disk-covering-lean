module

public import DiskCovering.N27.Lower.Classification.SupportAccounting

@[expose] public section

/-! The common support-price summation with arbitrary nonnegative outer
price. This permits the actual first and second lines to share one proof. -/
namespace DiskCovering.N27.Classification.SupportAccounting
open scoped BigOperators

theorem paid_bound_general {k b : ℕ} (owner : Fin k → Fin b)
    (charge beta : Fin b → ℝ) (p single multiple cap : ℝ) (hp : 0 ≤ p)
    (hcentral : Real.pi ≤ ∑ o ∈ used owner, charge o)
    (houter : Real.pi ≤ ∑ o : Fin b, beta o)
    (hcap : ∀ o, beta o ≤ cap)
    (hsingle : ∀ o ∈ used owner, multiplicity owner o = 1 →
      charge o + p * beta o < single)
    (hmultiple : ∀ o ∈ used owner, 2 ≤ multiplicity owner o →
      charge o + p * beta o < multiple) :
    (1 + p) * Real.pi <
      (((used owner).card : ℝ) - (repeated owner).card) * single +
        (repeated owner).card * multiple +
        p * ((b : ℝ) - (used owner).card) * cap := by
  classical
  have hused : (used owner).Nonempty := by
    by_contra hnot
    have he : used owner = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnot
    rw [he, Finset.sum_empty] at hcentral
    linarith [Real.pi_pos]
  have hlocal (o : Fin b) (ho : o ∈ used owner) :
      charge o + p * beta o < (single : ℝ) +
        (if 2 ≤ multiplicity owner o then (multiple - single : ℝ) else 0) := by
    by_cases hm : 2 ≤ multiplicity owner o
    · rw [ite_eq_left hm]
      linarith [hmultiple o ho hm]
    · rw [ite_eq_right hm, add_zero]
      exact hsingle o ho (by have := multiplicity_pos owner ho; omega)
  have hlt : (∑ o ∈ used owner, (charge o + p * beta o)) <
      ∑ o ∈ used owner, ((single : ℝ) +
        if 2 ≤ multiplicity owner o then (multiple - single : ℝ) else 0) := by
    apply Finset.sum_lt_sum
    · intro o ho
      exact (hlocal o ho).le
    · obtain ⟨o, ho⟩ := hused
      exact ⟨o, ho, hlocal o ho⟩
  have hrepeat : (∑ o ∈ used owner,
      if 2 ≤ multiplicity owner o then (multiple - single : ℝ) else 0) =
      ((repeated owner).card : ℝ) * (multiple - single) := by
    rw [← Finset.sum_filter]
    simp [repeated, mul_sub]
  have hright : (∑ o ∈ used owner, ((single : ℝ) +
      if 2 ≤ multiplicity owner o then (multiple - single : ℝ) else 0)) =
      ((used owner).card : ℝ) * single +
        ((repeated owner).card : ℝ) * (multiple - single) := by
    rw [Finset.sum_add_distrib, hrepeat]
    simp
  have hleft : (∑ o ∈ used owner, (charge o + p * beta o)) =
      (∑ o ∈ used owner, charge o) + p * ∑ o ∈ used owner, beta o := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hright, hleft] at hlt
  have hout : (∑ o ∈ (Finset.univ \ used owner), beta o) ≤
      (((Finset.univ \ used owner).card : ℕ) : ℝ) * cap := by
    calc
      _ ≤ ∑ _o ∈ (Finset.univ \ used owner), (cap : ℝ) :=
        Finset.sum_le_sum (fun o _ => hcap o)
      _ = _ := by simp
  have hsplit : (∑ o ∈ (Finset.univ \ used owner), beta o) =
      (∑ o : Fin b, beta o) - ∑ o ∈ used owner, beta o :=
    Finset.sum_sdiff_eq_sub (Finset.subset_univ _)
  have hcard : (Finset.univ \ used owner).card + (used owner).card = b := by
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (used owner))
  have hcardR : (((Finset.univ \ used owner).card : ℕ) : ℝ) +
      ((used owner).card : ℝ) = b := by exact_mod_cast hcard
  have hcardEq : (((Finset.univ \ used owner).card : ℕ) : ℝ) =
      (b : ℝ) - (used owner).card := by linarith
  rw [hsplit, hcardEq] at hout
  have houtP := mul_le_mul_of_nonneg_left hout hp
  calc
    (1 + p) * Real.pi = Real.pi + p * Real.pi := by ring
    _ ≤ (∑ o ∈ used owner, charge o) + p * ∑ o : Fin b, beta o :=
      add_le_add hcentral (mul_le_mul_of_nonneg_left houter hp)
    _ = ((∑ o ∈ used owner, charge o) + p * ∑ o ∈ used owner, beta o) +
        p * ((∑ o : Fin b, beta o) - ∑ o ∈ used owner, beta o) := by ring
    _ < (((used owner).card : ℝ) * single +
        ((repeated owner).card : ℝ) * (multiple - single)) +
        p * (((b : ℝ) - (used owner).card) * cap) :=
      add_lt_add_of_lt_of_le hlt houtP
    _ = _ := by ring


end DiskCovering.N27.Classification.SupportAccounting

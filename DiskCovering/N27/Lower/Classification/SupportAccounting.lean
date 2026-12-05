module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic

@[expose] public section

/-!
# One charge per physical owner

An edge-to-owner assignment is a function on the original labels.  Its
fibers account for all repeated, including nonadjacent, supporting edges.
The elementary price algebra is proved separately from the missing angular
coverage and scalar interval inequalities; no price is imported as an axiom.
-/

namespace DiskCovering.N27.Classification.SupportAccounting

open scoped BigOperators

def used {k b : ℕ} (owner : Fin k → Fin b) : Finset (Fin b) :=
  Finset.univ.image owner

def multiplicity {k b : ℕ} (owner : Fin k → Fin b) (o : Fin b) : ℕ :=
  (Finset.univ.filter fun i => owner i = o).card

def repeated {k b : ℕ} (owner : Fin k → Fin b) : Finset (Fin b) :=
  (used owner).filter fun o => 2 ≤ multiplicity owner o

theorem multiplicity_pos {k b : ℕ} (owner : Fin k → Fin b) {o : Fin b}
    (ho : o ∈ used owner) : 1 ≤ multiplicity owner o := by
  obtain ⟨i, _hi, hie⟩ := Finset.mem_image.mp ho
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hie⟩⟩

theorem multiplicity_zero_of_not_used {k b : ℕ} (owner : Fin k → Fin b) {o : Fin b}
    (ho : o ∉ used owner) : multiplicity owner o = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  exact ho (Finset.mem_image.mpr
    ⟨i, Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩)

theorem multiplicity_sum {k b : ℕ} (owner : Fin k → Fin b) :
    (∑ o ∈ used owner, multiplicity owner o) = k := by
  have hsum : (∑ o : Fin b, multiplicity owner o) = k := by
    calc
      _ = ∑ o : Fin b, ∑ i : Fin k, if owner i = o then 1 else 0 := by
        simp [multiplicity]
      _ = ∑ i : Fin k, ∑ o : Fin b, if owner i = o then 1 else 0 :=
        Finset.sum_comm
      _ = k := by simp
  have hrestrict : (∑ o ∈ used owner, multiplicity owner o) =
      ∑ o : Fin b, multiplicity owner o := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro o _ho hout
    exact multiplicity_zero_of_not_used owner hout
  exact hrestrict.trans hsum

/-- A repeated physical owner consumes at least one edge in addition to
the first edge charged to each used owner.  No adjacency of its occurrences
is required. -/
theorem used_add_repeated_le {k b : ℕ} (owner : Fin k → Fin b) :
    (used owner).card + (repeated owner).card ≤ k := by
  have hlocal (o : Fin b) (ho : o ∈ used owner) :
      1 + (if 2 ≤ multiplicity owner o then 1 else 0) ≤ multiplicity owner o := by
    have hpos := multiplicity_pos owner ho
    split_ifs <;> omega
  have hsum := Finset.sum_le_sum hlocal
  rw [multiplicity_sum owner] at hsum
  simpa [repeated, Finset.sum_add_distrib] using hsum

theorem used_le_owners {k b : ℕ} (owner : Fin k → Fin b) :
    (used owner).card ≤ b := by
  simpa using Finset.card_le_card (Finset.subset_univ (used owner))

theorem repeated_le_used {k b : ℕ} (owner : Fin k → Fin b) :
    (repeated owner).card ≤ (used owner).card := Finset.card_filter_le _ _

/-- The full finite charging calculation.  `beta` is charged once on the
whole physical owner set.  An owner with several supporting edges receives
one multi-support price, independently of where those edges occur. -/
theorem paid_bound_of_pointwise {k b : ℕ} (owner : Fin k → Fin b)
    (charge beta : Fin b → ℝ)
    (hcentral : Real.pi ≤ ∑ o ∈ used owner, charge o)
    (houter : Real.pi ≤ ∑ o : Fin b, beta o)
    (hcap : ∀ o, beta o ≤ 233 / 1000)
    (hsingle : ∀ o ∈ used owner, multiplicity owner o = 1 →
      charge o + (4 / 5) * beta o < 107 / 200)
    (hmultiple : ∀ o ∈ used owner, 2 ≤ multiplicity owner o →
      charge o + (4 / 5) * beta o < 73 / 100) :
    (9 / 5) * Real.pi <
      (((used owner).card : ℝ) - (repeated owner).card) * (107 / 200) +
        (repeated owner).card * (73 / 100) +
        (4 / 5) * ((b : ℝ) - (used owner).card) * (233 / 1000) := by
  classical
  have hused : (used owner).Nonempty := by
    by_contra hnot
    have he : used owner = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnot
    rw [he, Finset.sum_empty] at hcentral
    linarith [Real.pi_pos]
  have hlocal (o : Fin b) (ho : o ∈ used owner) :
      charge o + (4 / 5) * beta o < (107 / 200 : ℝ) +
        (if 2 ≤ multiplicity owner o then (73 / 100 - 107 / 200 : ℝ) else 0) := by
    by_cases hm : 2 ≤ multiplicity owner o
    · rw [ite_eq_left hm]
      linarith [hmultiple o ho hm]
    · rw [ite_eq_right hm, add_zero]
      exact hsingle o ho (by have := multiplicity_pos owner ho; omega)
  have hlt : (∑ o ∈ used owner, (charge o + (4 / 5) * beta o)) <
      ∑ o ∈ used owner, ((107 / 200 : ℝ) +
        if 2 ≤ multiplicity owner o then (73 / 100 - 107 / 200 : ℝ) else 0) := by
    apply Finset.sum_lt_sum
    · intro o ho
      exact (hlocal o ho).le
    · obtain ⟨o, ho⟩ := hused
      exact ⟨o, ho, hlocal o ho⟩
  have hrepeat : (∑ o ∈ used owner,
      if 2 ≤ multiplicity owner o then (73 / 100 - 107 / 200 : ℝ) else 0) =
      ((repeated owner).card : ℝ) * (73 / 100 - 107 / 200) := by
    rw [← Finset.sum_filter]
    simp [repeated, mul_sub]
  have hright : (∑ o ∈ used owner, ((107 / 200 : ℝ) +
      if 2 ≤ multiplicity owner o then (73 / 100 - 107 / 200 : ℝ) else 0)) =
      ((used owner).card : ℝ) * (107 / 200) +
        ((repeated owner).card : ℝ) * (73 / 100 - 107 / 200) := by
    rw [Finset.sum_add_distrib, hrepeat]
    simp
  have hleft : (∑ o ∈ used owner, (charge o + (4 / 5) * beta o)) =
      (∑ o ∈ used owner, charge o) + (4 / 5) * ∑ o ∈ used owner, beta o := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hright, hleft] at hlt
  have hout : (∑ o ∈ (Finset.univ \ used owner), beta o) ≤
      (((Finset.univ \ used owner).card : ℕ) : ℝ) * (233 / 1000) := by
    calc
      _ ≤ ∑ _o ∈ (Finset.univ \ used owner), (233 / 1000 : ℝ) :=
        Finset.sum_le_sum (fun o _ => hcap o)
      _ = _ := by simp
  have hsplit : (∑ o ∈ (Finset.univ \ used owner), beta o) =
      (∑ o : Fin b, beta o) - ∑ o ∈ used owner, beta o :=
    Finset.sum_sdiff_eq_sub (Finset.subset_univ _)
  have hcard : (Finset.univ \ used owner).card + (used owner).card = b := by
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (used owner))
  have hcardR : (((Finset.univ \ used owner).card : ℕ) : ℝ) +
      ((used owner).card : ℝ) = b := by exact_mod_cast hcard
  rw [hsplit] at hout
  nlinarith

/-- The exact common-support-line elimination in central §4.  All casts
occur before subtraction, so no truncated natural subtraction is used. -/
theorem priced_sum_le_shell {b k K m : ℕ} (hcount : K + m ≤ k) :
    ((K : ℝ) - m) * (107 / 200) + m * (73 / 100) +
        (4 / 5) * ((b : ℝ) - K) * (233 / 1000) ≤
      k * (107 / 200) + (4 / 5) * ((b : ℝ) - k) * (233 / 1000) := by
  have hc : (K : ℝ) + m ≤ k := by exact_mod_cast hcount
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  nlinarith

theorem low_owner_price_contradiction {b k K m : ℕ}
    (hb : b ≤ 15) (hk : k ≤ 8) (hcount : K + m ≤ k)
    (hpaid : (9 / 5) * Real.pi <
      ((K : ℝ) - m) * (107 / 200) + m * (73 / 100) +
        (4 / 5) * ((b : ℝ) - K) * (233 / 1000)) : False := by
  have hupper := priced_sum_le_shell (b := b) hcount
  have hbR : (b : ℝ) ≤ 15 := by exact_mod_cast hb
  have hkR : (k : ℝ) ≤ 8 := by exact_mod_cast hk
  have hpi := Real.pi_gt_d20
  norm_num at hpi
  nlinarith

/-- Once the actual direction cover and pointwise support prices have
provided the displayed paid inequality, the physical assignment itself
forces nine shell edges for B ≤ 15.  The geometric inequality is explicit
here and is not asserted to follow merely from a count or an external PASS. -/
theorem nine_edges_of_paid_bound {k b : ℕ} (owner : Fin k → Fin b)
    (hb : b ≤ 15)
    (hpaid : (9 / 5) * Real.pi <
      (((used owner).card : ℝ) - (repeated owner).card) * (107 / 200) +
        (repeated owner).card * (73 / 100) +
        (4 / 5) * ((b : ℝ) - (used owner).card) * (233 / 1000)) : 9 ≤ k := by
  by_contra hnot
  exact low_owner_price_contradiction hb (by omega) (used_add_repeated_le owner) hpaid


end DiskCovering.N27.Classification.SupportAccounting

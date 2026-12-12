module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
Finite interval packing by deleting a leftmost interval.
The proof uses only finite minima, finite sums and linear real arithmetic.
It is the common length budget for boundary caps and disjoint central cones;
no Lebesgue measure, integration or winding-number API is required.
-/

namespace DiskCovering.Geometry.FiniteComplex.FiniteIntervalPacking

open scoped BigOperators

theorem interval_order_of_disjoint {lo hi lo' hi' : ℝ}
    (hself : lo < hi) (hself' : lo' < hi')
    (hdisjoint : ∀ x, x ∈ Set.Ioo lo hi → x ∈ Set.Ioo lo' hi' → False) :
    hi ≤ lo' ∨ hi' ≤ lo := by
  by_contra hnot
  have hcross : lo' < hi ∧ lo < hi' := by
    push Not at hnot
    exact ⟨hnot.1, hnot.2⟩
  let L := max lo lo'
  let H := min hi hi'
  have hLH : L < H := by
    dsimp [L, H]
    exact lt_min (max_lt hself hcross.1) (max_lt hcross.2 hself')
  let x := (L+H)/2
  have hxL : L < x := by dsimp [x]; linarith
  have hxH : x < H := by dsimp [x]; linarith
  have hlo : lo ≤ L := le_max_left _ _
  have hlo' : lo' ≤ L := le_max_right _ _
  have hhi : H ≤ hi := min_le_left _ _
  have hhi' : H ≤ hi' := min_le_right _ _
  exact hdisjoint x ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩

/-- Positive intervals inside [L,H], with pairwise ordered interiors, have
total length at most H-L. The bounds vary during the finite induction. -/
theorem sum_positive_lengths_le {ι : Type*} (s : Finset ι) (lo hi : ι → ℝ) :
    ∀ {L H : ℝ}, L ≤ H →
      (∀ i ∈ s, L ≤ lo i ∧ lo i < hi i ∧ hi i ≤ H) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i) →
      (∑ i ∈ s, (hi i-lo i)) ≤ H-L := by
  classical
  refine Finset.strongInductionOn s (p := fun t => ∀ {L H : ℝ}, L ≤ H →
      (∀ i ∈ t, L ≤ lo i ∧ lo i < hi i ∧ hi i ≤ H) →
      (∀ i ∈ t, ∀ j ∈ t, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i) →
      (∑ i ∈ t, (hi i-lo i)) ≤ H-L) ?_
  intro s ih L H hLH hbox horder
  by_cases hempty : s = ∅
  · subst s
    simpa using (sub_nonneg.mpr hLH)
  have hs : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
  obtain ⟨i, hiMem, hmin⟩ :=
    Set.exists_min_image (s : Set ι) lo s.finite_toSet hs
  have hiBox := hbox i hiMem
  have hrest (j : ι) (hj : j ∈ s.erase i) :
      hi i ≤ lo j ∧ lo j < hi j ∧ hi j ≤ H := by
    obtain ⟨hji, hjMem⟩ := Finset.mem_erase.mp hj
    have hjBox := hbox j hjMem
    have hleast := hmin j hjMem
    rcases horder i hiMem j hjMem (Ne.symm hji) with hforward | hback
    · exact ⟨hforward, hjBox.2.1, hjBox.2.2⟩
    · have : False := by linarith [hjBox.2.1]
      exact this.elim
  have hremaining := ih (s.erase i) (Finset.erase_ssubset hiMem)
    hiBox.2.2 hrest
    (fun j hj k hk hjk => horder j (Finset.mem_of_mem_erase hj)
      k (Finset.mem_of_mem_erase hk) hjk)
  have hsum := Finset.sum_erase_add s (fun j => hi j-lo j) hiMem
  linarith [hremaining, hsum, hiBox.1]

/-- Zero length intervals can be discarded. This form accepts genuine
nonnegative arc lengths without adding a nondegeneracy condition. -/
theorem sum_lengths_le {ι : Type*} (s : Finset ι) (lo hi : ι → ℝ)
    {L H : ℝ} (hLH : L ≤ H)
    (hbox : ∀ i ∈ s, L ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ H)
    (hdisjoint : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x,
      x ∈ Set.Ioo (lo i) (hi i) → x ∈ Set.Ioo (lo j) (hi j) → False) :
    (∑ i ∈ s, (hi i-lo i)) ≤ H-L := by
  classical
  let positive := s.filter (fun i => lo i < hi i)
  have hpositiveBox (i : ι) (hiMem : i ∈ positive) :
      L ≤ lo i ∧ lo i < hi i ∧ hi i ≤ H := by
    obtain ⟨his, hlt⟩ := Finset.mem_filter.mp hiMem
    exact ⟨(hbox i his).1, hlt, (hbox i his).2.2⟩
  have hpositiveOrder (i : ι) (hiMem : i ∈ positive)
      (j : ι) (hjMem : j ∈ positive) (hij : i ≠ j) :
      hi i ≤ lo j ∨ hi j ≤ lo i := by
    obtain ⟨his, hilt⟩ := Finset.mem_filter.mp hiMem
    obtain ⟨hjs, hjlt⟩ := Finset.mem_filter.mp hjMem
    exact interval_order_of_disjoint hilt hjlt (hdisjoint i his j hjs hij)
  have hp := sum_positive_lengths_le positive lo hi hLH hpositiveBox hpositiveOrder
  have hsum : (∑ i ∈ positive, (hi i-lo i)) = ∑ i ∈ s, (hi i-lo i) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i his hnot
    have hle := (hbox i his).2.1
    have hnotlt : ¬ lo i < hi i := by
      intro hlt
      exact hnot (Finset.mem_filter.mpr ⟨his, hlt⟩)
    linarith
  rw [hsum] at hp
  exact hp

end DiskCovering.Geometry.FiniteComplex.FiniteIntervalPacking

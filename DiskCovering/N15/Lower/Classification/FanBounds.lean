module

public import DiskCovering.N15.Lower.Classification.StrictCover

@[expose] public section

/-!
Finite responsibility budgets for chords and whole fans.  These statements
use the sums of the actual responsibility variables, so missing ear owners
cannot disappear from the complement budget.  Producing the chord-cap
dichotomy and the common-inner short footprint from the real mesh remains
a distinct geometric obligation.
-/

namespace DiskCovering.N15.Lower.Classification

open scoped BigOperators

theorem responsibility_subset_upper {B : ℕ} (a : Fin B → ℝ)
    (hcap : ∀ i, a i ≤ responsibilityCap) (s : Finset (Fin B)) :
    (∑ i ∈ s, a i) ≤ (s.card : ℝ) * responsibilityCap := by
  calc
    _ ≤ ∑ _i ∈ s, responsibilityCap := Finset.sum_le_sum (fun i _ => hcap i)
    _ = _ := by simp

/-- A selected owner consumes one and only one responsibility variable.
The unselected owner count is the exact finite-set complement cardinality. -/
theorem responsibility_subset_lower {B : ℕ} (a : Fin B → ℝ)
    (hsum : (∑ i, a i) = 1)
    (hcap : ∀ i, a i ≤ responsibilityCap) (s : Finset (Fin B)) :
    1 - ((B - s.card : ℕ) : ℝ) * responsibilityCap ≤ ∑ i ∈ s, a i := by
  classical
  have hc := responsibility_subset_upper a hcap (Finset.univ \ s)
  have hcard : (Finset.univ \ s).card = B - s.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s)]
    simp
  have he : (∑ i ∈ Finset.univ \ s, a i) = 1 - ∑ i ∈ s, a i := by
    rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ s)]
    rw [hsum]
  rw [hcard, he] at hc
  linarith

/-- A short common-inner footprint limits the full number of original
outer steps, including the intermediate owners of decorated ear edges. -/
theorem whole_fan_step_bound {B steps : ℕ}
    (a : Fin B → ℝ) (hsum : (∑ i, a i) = 1)
    (hcap : ∀ i, a i ≤ responsibilityCap)
    (owners : Finset (Fin B)) (hcard : owners.card = steps + 1)
    (hfootprint : (∑ i ∈ owners, a i) ≤ sixRodCap) :
    steps ≤ B - 7 := by
  have hlow := responsibility_subset_lower a hsum hcap owners
  have howners : owners.card ≤ B := by simpa using Finset.card_le_univ owners
  rw [hcard] at hlow howners
  by_contra! hn
  have hcomp : B - (steps + 1) ≤ 5 := by omega
  have hcompR : ((B - (steps + 1) : ℕ) : ℝ) ≤ 5 := by exact_mod_cast hcomp
  have hp := mul_le_mul_of_nonneg_right hcompR responsibilityCap_pos.le
  have hs := short_cap_budget.2.2.2.1
  linarith

/-- The four-rod comparison has two circular branches.  The small original
owner block cannot be the long branch; its complement must contain at
least eight original owners. -/
theorem outer_chord_span_bound {B d : ℕ}
    (a : Fin B → ℝ) (hsum : (∑ i, a i) = 1)
    (hcap : ∀ i, a i ≤ responsibilityCap)
    (block : Finset (Fin B)) (hcard : block.card = d + 1)
    (hsmall : d + 1 ≤ 7)
    (hfour : (∑ i ∈ block, a i) ≤ fourRodCap ∨
      1 - fourRodCap ≤ ∑ i ∈ block, a i) :
    d ≤ B - 9 := by
  have hupper := responsibility_subset_upper a hcap block
  have hlow := responsibility_subset_lower a hsum hcap block
  have hblock : block.card ≤ B := by simpa using Finset.card_le_univ block
  rw [hcard] at hupper hlow hblock
  have hsmallR : ((d + 1 : ℕ) : ℝ) ≤ 7 := by exact_mod_cast hsmall
  have hprod := mul_le_mul_of_nonneg_right hsmallR responsibilityCap_pos.le
  have hshort : (∑ i ∈ block, a i) ≤ fourRodCap := by
    rcases hfour with hh | hh
    · exact hh
    · have hs := short_cap_budget.1
      linarith
  by_contra! hn
  have hcomp : B - (d + 1) ≤ 7 := by omega
  have hcompR : ((B - (d + 1) : ℕ) : ℝ) ≤ 7 := by exact_mod_cast hcomp
  have hp := mul_le_mul_of_nonneg_right hcompR responsibilityCap_pos.le
  have hs := short_cap_budget.1
  linarith

theorem no_outer_chord_ten {d : ℕ}
    (hd : 2 ≤ d) (hbound : d ≤ 10 - 9) : False := by omega

theorem eleven_outer_chord_is_single_ear {d : ℕ}
    (hd : 2 ≤ d) (hbound : d ≤ 11 - 9) : d = 2 := by omega

theorem ten_whole_fan_steps {s : ℕ} (h : s ≤ 10 - 7) : s ≤ 3 := by omega

theorem eleven_whole_fan_steps {s : ℕ} (h : s ≤ 11 - 7) : s ≤ 4 := by omega

/-- In the N15 positive-fan domain, the minimum-degree-four filter follows
already from the two polygon neighbours and at least one active fan edge.
It therefore adds no unproved irredundant-triangle requirement to this
particular positive-fan enumeration. -/
theorem positive_fan_degree_four {kernelDegree activeEdges : ℕ}
    (hcore : 2 ≤ kernelDegree) (hfan : 1 ≤ activeEdges) :
    4 ≤ kernelDegree + activeEdges + 1 := by omega

end DiskCovering.N15.Lower.Classification

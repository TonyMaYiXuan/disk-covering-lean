module

public import DiskCovering.N23.Lower.Classification.ActualCapacity
public import DiskCovering.N23.Lower.Classification.CycleShell

@[expose] public section

/-! Scalar reductions of the physical capacity theorem. A repeated support
owner loses at least 58/1000 compared with paying each of its edges
separately; an owner used three times loses at least 179/1000. These losses
are finite counting identities, with no search over planar graphs. -/
namespace DiskCovering.N23.Lower.Classification
open Root (gapCap)
open Geometry.Basic (length)

open scoped BigOperators
noncomputable section

namespace CapacityBounds

def loss (m : ℕ) : ℚ := DiskCovering.N23.Lower.Classification.CapacityInput.singleCost * m - cost m

theorem loss_nonneg (m : ℕ) : 0 ≤ (loss m : ℝ) := by
  by_cases h0 : m = 0
  · subst m
    norm_num [loss, cost]
  by_cases h1 : m = 1
  · subst m
    norm_num [loss, cost]
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  norm_num [loss, cost, h0, h1, DiskCovering.N23.Lower.Classification.CapacityInput.singleCost, DiskCovering.N23.Lower.Classification.CapacityInput.repeatCost]
  linarith

theorem loss_repeat {m : ℕ} (h : 2 ≤ m) : 58 / 1000 ≤ (loss m : ℝ) := by
  have h0 : m ≠ 0 := by omega
  have h1 : m ≠ 1 := by omega
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast h
  norm_num [loss, cost, h0, h1, DiskCovering.N23.Lower.Classification.CapacityInput.singleCost, DiskCovering.N23.Lower.Classification.CapacityInput.repeatCost]
  linarith

theorem loss_triple {m : ℕ} (h : 3 ≤ m) : 179 / 1000 ≤ (loss m : ℝ) := by
  have h0 : m ≠ 0 := by omega
  have h1 : m ≠ 1 := by omega
  have hm : (3 : ℝ) ≤ m := by exact_mod_cast h
  norm_num [loss, cost, h0, h1, DiskCovering.N23.Lower.Classification.CapacityInput.singleCost, DiskCovering.N23.Lower.Classification.CapacityInput.repeatCost]
  linarith

end CapacityBounds

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

def lossSum : ℝ := ∑ j : Fin C.K, (DiskCovering.N23.Lower.Classification.CapacityBounds.loss (C.multiplicity j) : ℝ)

def repeatedOwners : Finset (Fin C.K) := Finset.univ.filter (fun j => 2 ≤ C.multiplicity j)

theorem lossSum_nonneg : 0 ≤ C.lossSum :=
  Finset.sum_nonneg (fun j _ => DiskCovering.N23.Lower.Classification.CapacityBounds.loss_nonneg (C.multiplicity j))

theorem lossSum_of_repeat (j : Fin C.K) (hj : 2 ≤ C.multiplicity j) :
    58 / 1000 ≤ C.lossSum := by
  exact (DiskCovering.N23.Lower.Classification.CapacityBounds.loss_repeat hj).trans
    (Finset.single_le_sum (fun k _ => DiskCovering.N23.Lower.Classification.CapacityBounds.loss_nonneg (C.multiplicity k))
      (Finset.mem_univ j))

theorem lossSum_of_triple (j : Fin C.K) (hj : 3 ≤ C.multiplicity j) :
    179 / 1000 ≤ C.lossSum := by
  exact (DiskCovering.N23.Lower.Classification.CapacityBounds.loss_triple hj).trans
    (Finset.single_le_sum (fun k _ => DiskCovering.N23.Lower.Classification.CapacityBounds.loss_nonneg (C.multiplicity k))
      (Finset.mem_univ j))

theorem repeated_loss : (C.repeatedOwners.card : ℝ) * (58 / 1000) ≤ C.lossSum := by
  classical
  have hs : (∑ _j ∈ C.repeatedOwners, (58 / 1000 : ℝ)) ≤
      ∑ j ∈ C.repeatedOwners, (DiskCovering.N23.Lower.Classification.CapacityBounds.loss (C.multiplicity j) : ℝ) := by
    apply Finset.sum_le_sum
    intro j hj
    exact DiskCovering.N23.Lower.Classification.CapacityBounds.loss_repeat (Finset.mem_filter.mp hj).2
  have hu : (∑ j ∈ C.repeatedOwners, (DiskCovering.N23.Lower.Classification.CapacityBounds.loss (C.multiplicity j) : ℝ)) ≤
      C.lossSum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ => DiskCovering.N23.Lower.Classification.CapacityBounds.loss_nonneg (C.multiplicity j))
  simpa only [Finset.sum_const, nsmul_eq_mul] using hs.trans hu

theorem total_cost_eq :
    (∑ j : Fin C.K, (DiskCovering.N23.Lower.Classification.CapacityBounds.cost (C.multiplicity j) : ℝ)) =
      (121 / 1000) * C.cycle.length - C.lossSum := by
  have hm : (∑ j : Fin C.K, (C.multiplicity j : ℝ)) = C.cycle.length := by
    exact_mod_cast C.multiplicity_sum
  have hid (j : Fin C.K) :
      (DiskCovering.N23.Lower.Classification.CapacityBounds.cost (C.multiplicity j) : ℝ) =
        (121 / 1000) * C.multiplicity j - (DiskCovering.N23.Lower.Classification.CapacityBounds.loss (C.multiplicity j) : ℝ) := by
    simp only [DiskCovering.N23.Lower.Classification.CapacityBounds.loss, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast]
    norm_num [DiskCovering.N23.Lower.Classification.CapacityInput.singleCost]
  calc
    _ = ∑ j : Fin C.K, ((121 / 1000) * C.multiplicity j -
        (DiskCovering.N23.Lower.Classification.CapacityBounds.loss (C.multiplicity j) : ℝ)) :=
      Finset.sum_congr rfl (fun j _ => hid j)
    _ = (121 / 1000) * C.cycle.length - C.lossSum := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hm]
      rfl

/-- Every omitted owner is still charged its actual arc in the complete
partition. Only its nonnegative deficit is discarded in this inequality. -/
theorem used_deficit_le :
    (C.K : ℝ) * (gapCap : ℝ) - (∑ j : Fin C.K, (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j)) ≤
      (D.B : ℝ) * (gapCap : ℝ) - 1 := by
  have ho : (∑ j : Fin (D.B - C.K), (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.omittedOwner j)) ≤
      ((D.B - C.K : ℕ) : ℝ) * (gapCap : ℝ) := by
    have h := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin (D.B - C.K)))) =>
      (D.arc_lt_gapCap (C.omittedOwner j)).le)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  have hn : (C.K : ℝ) + ((D.B - C.K : ℕ) : ℝ) = D.B := by
    exact_mod_cast (Nat.add_sub_of_le C.used_count_le_boundary)
  have hs := C.actual_arc_partition_sum
  have hmul : (C.K : ℝ) * (gapCap : ℝ) + ((D.B - C.K : ℕ) : ℝ) * (gapCap : ℝ) =
      (D.B : ℝ) * (gapCap : ℝ) := by rw [← add_mul, hn]
  linarith

theorem actual_priced_capacity :
    1 ≤ (∑ j : Fin C.K, (DiskCovering.N23.Lower.Classification.CapacityBounds.cost (C.multiplicity j) : ℝ)) +
      (DiskCovering.N23.Lower.Classification.CapacityInput.price : ℝ) * ((D.B : ℝ) * (gapCap : ℝ) - 1) := by
  have hline (j : Fin C.K) :
      DiskCovering.N23.Lower.Classification.CapacityBounds.groupCapacity (C.multiplicity j) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j)) ≤
        (DiskCovering.N23.Lower.Classification.CapacityBounds.cost (C.multiplicity j) : ℝ) + (DiskCovering.N23.Lower.Classification.CapacityInput.price : ℝ) *
          ((gapCap : ℝ) - (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j)) := by
    rw [DiskCovering.N23.Lower.Classification.CapacityBounds.groupCapacity_eq (C.multiplicity_positive j)]
    exact DiskCovering.N23.Lower.Classification.CapacityBounds.priced (C.multiplicity j) (D.physical_arc _)
      (D.arc_lt_gapCap _).le
  have hs := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin C.K))) => hline j)
  have hcap := C.actual_capacity.trans hs
  have hp : 0 ≤ (DiskCovering.N23.Lower.Classification.CapacityInput.price : ℝ) := by norm_num [DiskCovering.N23.Lower.Classification.CapacityInput.price]
  have hdef := mul_le_mul_of_nonneg_left C.used_deficit_le hp
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hcap
  linarith

/-- The common rational inequality used below. The only inputs are the
actual cycle length, actual owner multiplicities, and the whole boundary. -/
theorem scalar_budget :
    1 ≤ (121 / 1000 : ℝ) * C.cycle.length - C.lossSum +
      (1570796327 / 1000000000) * ((D.B : ℝ) * (804154286 / 10000000000) - 1) := by
  have h := C.actual_priced_capacity
  rw [C.total_cost_eq] at h
  norm_num [DiskCovering.N23.Lower.Classification.CapacityInput.price, gapCap] at h ⊢
  exact h

theorem b13_eight_le (hB : D.B = 13) : 8 ≤ C.cycle.length := by
  by_contra hn
  have hm : (C.cycle.length : ℝ) ≤ 7 := by exact_mod_cast (show C.cycle.length ≤ 7 by omega)
  have h := C.scalar_budget
  rw [hB] at h
  norm_num at h
  nlinarith [C.lossSum_nonneg]

theorem b13_eight_distinct (hB : D.B = 13) (hm : C.cycle.length = 8) :
    ∀ j : Fin C.K, C.multiplicity j = 1 := by
  intro j
  by_contra hn
  have hj : 2 ≤ C.multiplicity j := by have h := C.multiplicity_positive j; omega
  have h := C.scalar_budget
  rw [hB, hm] at h
  norm_num at h
  nlinarith [C.lossSum_of_repeat j hj]

theorem b14_seven_distinct (hB : D.B = 14) (hm : C.cycle.length = 7) :
    ∀ j : Fin C.K, C.multiplicity j = 1 := by
  intro j
  by_contra hn
  have hj : 2 ≤ C.multiplicity j := by have h := C.multiplicity_positive j; omega
  have h := C.scalar_budget
  rw [hB, hm] at h
  norm_num at h
  nlinarith [C.lossSum_of_repeat j hj]

/-- Exactly the three ordinary domains where a triple support is forbidden.
They are obtained by inequalities, not an owner-pattern table. -/
theorem multiplicity_le_two
    (hcase : (D.B = 13 ∧ C.cycle.length ≤ 9) ∨
      (D.B = 14 ∧ C.cycle.length ≤ 8) ∨ (D.B = 15 ∧ C.cycle.length ≤ 7))
    (j : Fin C.K) : C.multiplicity j ≤ 2 := by
  by_contra hn
  have hj : 3 ≤ C.multiplicity j := by omega
  have h := C.scalar_budget
  have hl := C.lossSum_of_triple j hj
  have impossible (b m : ℕ) (hb : D.B = b) (hm : C.cycle.length ≤ m)
      (hsmall : (121 / 1000 : ℝ) * m - 179 / 1000 +
        (1570796327 / 1000000000) * ((b : ℝ) * (804154286 / 10000000000) - 1) < 1) :
      False := by
    have hm' : (C.cycle.length : ℝ) ≤ m := by exact_mod_cast hm
    rw [hb] at h
    nlinarith
  rcases hcase with ⟨hB, hm⟩ | ⟨hB, hm⟩ | ⟨hB, hm⟩
  · exact impossible 13 9 hB hm (by norm_num)
  · exact impossible 14 8 hB hm (by norm_num)
  · exact impossible 15 7 hB hm (by norm_num)

theorem repeated_count_le_two
    (hcase : (D.B = 13 ∧ C.cycle.length ≤ 9) ∨
      (D.B = 14 ∧ C.cycle.length ≤ 8) ∨ (D.B = 15 ∧ C.cycle.length ≤ 7)) :
    C.repeatedOwners.card ≤ 2 := by
  by_contra hn
  have hd : (3 : ℝ) ≤ C.repeatedOwners.card := by
    exact_mod_cast (show 3 ≤ C.repeatedOwners.card by omega)
  have h := C.scalar_budget
  have hl := C.repeated_loss
  have impossible (b m : ℕ) (hb : D.B = b) (hm : C.cycle.length ≤ m)
      (hsmall : (121 / 1000 : ℝ) * m - 3 * (58 / 1000) +
        (1570796327 / 1000000000) * ((b : ℝ) * (804154286 / 10000000000) - 1) < 1) :
      False := by
    have hm' : (C.cycle.length : ℝ) ≤ m := by exact_mod_cast hm
    rw [hb] at h
    nlinarith
  rcases hcase with ⟨hB, hm⟩ | ⟨hB, hm⟩ | ⟨hB, hm⟩
  · exact impossible 13 9 hB hm (by norm_num)
  · exact impossible 14 8 hB hm (by norm_num)
  · exact impossible 15 7 hB hm (by norm_num)

theorem actual_multiplicity_le_two (j : Fin C.K) : C.multiplicity j ≤ 2 := by
  have hlen := C.length_add_boundary_le_twenty_two
  rcases D.boundary_count_range with h | h | h
  · exact C.multiplicity_le_two (Or.inl ⟨h, by omega⟩) j
  · exact C.multiplicity_le_two (Or.inr (Or.inl ⟨h, by omega⟩)) j
  · exact C.multiplicity_le_two (Or.inr (Or.inr ⟨h, by omega⟩)) j

theorem actual_repeated_count_le_two : C.repeatedOwners.card ≤ 2 := by
  have hlen := C.length_add_boundary_le_twenty_two
  rcases D.boundary_count_range with h | h | h
  · exact C.repeated_count_le_two (Or.inl ⟨h, by omega⟩)
  · exact C.repeated_count_le_two (Or.inr (Or.inl ⟨h, by omega⟩))
  · exact C.repeated_count_le_two (Or.inr (Or.inr ⟨h, by omega⟩))

end StrictVoronoiCover.ActualAngularCycle

end
end DiskCovering.N23.Lower.Classification

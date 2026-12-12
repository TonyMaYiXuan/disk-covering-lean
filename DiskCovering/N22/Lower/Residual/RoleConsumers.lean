module

public import DiskCovering.N22.Lower.Residual.MarkedCounts

@[expose] public section

namespace DiskCovering.N22.Lower.Residual.RoleConsumers

open scoped BigOperators
open CapacityKind
noncomputable section

def oneMarked {K : ℕ} (j : Fin K) (mark : CapacityKind) : Fin K → CapacityKind :=
  fun i => if i = j then mark else single

def twoMarked {K : ℕ} (j l : Fin K) (left right : CapacityKind) : Fin K → CapacityKind :=
  fun i => if i = j then left else if i = l then right else single

/-- A marked owner contributes once, independent of its position in the partition. -/
private theorem sum_oneMarked {K : ℕ} (j : Fin K) (mark : CapacityKind)
    (f : CapacityKind → ℝ) :
    (∑ i, f (oneMarked j mark i)) = (K : ℝ) * f single + (f mark - f single) := by
  classical
  calc
    _ = ∑ i : Fin K, (f single + if i = j then f mark - f single else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i = j <;> simp [oneMarked, h]
    _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]

/-- Two distinct marked owners contribute once each, with all other labels unchanged. -/
private theorem sum_twoMarked {K : ℕ} (j l : Fin K) (hne : j ≠ l)
    (left right : CapacityKind) (f : CapacityKind → ℝ) :
    (∑ i, f (twoMarked j l left right i)) =
      (K : ℝ) * f single + (f left - f single) + (f right - f single) := by
  classical
  calc
    _ = ∑ i : Fin K, (f single + (if i = j then f left - f single else 0) +
        (if i = l then f right - f single else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hj : i = j <;> by_cases hl : i = l
      · exact (hne (hj.symm.trans hl)).elim
      · subst i
        simp [twoMarked, hne]
      · subst i
        simp [twoMarked, hne.symm]
      · simp [twoMarked, hj, hl]
    _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]

theorem b15_seven_excluded_at (a : ArcPartition 15 7) (j l : Fin 7) (hne : j ≠ l)
    (hdomain : ∀ i, capacityDomain (twoMarked j l markedSingle markedSingle i) (a.usedArc i))
    (hcycle : 1 ≤ ∑ i, capacity (twoMarked j l markedSingle markedSingle i) (a.usedArc i)) : False := by
  refine exclude_priced a (twoMarked j l markedSingle markedSingle) (9 / 10) DiskCovering.N22.Lower.Residual.B15.sevenIntercept
    (by norm_num) hdomain ?_ hcycle ?_
  · intro i
    simp only [twoMarked]
    split_ifs <;> simp only [DiskCovering.N22.Lower.Residual.B15.sevenIntercept] <;>
      first
      | exact DiskCovering.N22.Lower.Residual.ScalarLines.mark7_F
      | exact DiskCovering.N22.Lower.Residual.MarkedLines.mark7_J
  · rw [sum_twoMarked j l hne markedSingle markedSingle DiskCovering.N22.Lower.Residual.B15.sevenIntercept]
    norm_num [DiskCovering.N22.Lower.Residual.B15.sevenIntercept, arcCap]

theorem b15_same_excluded_at (a : ArcPartition 15 6) (j : Fin 6)
    (hdomain : ∀ i, capacityDomain (oneMarked j markedDouble i) (a.usedArc i))
    (hcycle : 1 ≤ ∑ i, capacity (oneMarked j markedDouble i) (a.usedArc i)) : False := by
  refine exclude_priced a (oneMarked j markedDouble) (16 / 25) DiskCovering.N22.Lower.Residual.B15.sameIntercept
    (by norm_num) hdomain ?_ hcycle ?_
  · intro i
    simp only [oneMarked]
    split_ifs <;> simp only [DiskCovering.N22.Lower.Residual.B15.sameIntercept] <;>
      first
      | exact DiskCovering.N22.Lower.Residual.ScalarLines.mark6same_F
      | exact DiskCovering.N22.Lower.Residual.MarkedLines.mark6same_M
  · rw [sum_oneMarked j markedDouble DiskCovering.N22.Lower.Residual.B15.sameIntercept]
    norm_num [DiskCovering.N22.Lower.Residual.B15.sameIntercept, arcCap]

theorem b15_different_excluded_at (a : ArcPartition 15 6) (j l : Fin 6) (hne : j ≠ l)
    (hdomain : ∀ i, capacityDomain (twoMarked j l repeated markedSingle i) (a.usedArc i))
    (hcycle : 1 ≤ ∑ i, capacity (twoMarked j l repeated markedSingle i) (a.usedArc i)) : False := by
  refine exclude_priced a (twoMarked j l repeated markedSingle) (3 / 4) DiskCovering.N22.Lower.Residual.B15.differentIntercept
    (by norm_num) hdomain ?_ hcycle ?_
  · intro i
    simp only [twoMarked]
    split_ifs <;> simp only [DiskCovering.N22.Lower.Residual.B15.differentIntercept] <;>
      first
      | exact DiskCovering.N22.Lower.Residual.ScalarLines.mark6different_F
      | exact DiskCovering.N22.Lower.Residual.ScalarLines.mark6different_G
      | exact DiskCovering.N22.Lower.Residual.MarkedLines.mark6different_J
  · rw [sum_twoMarked j l hne repeated markedSingle DiskCovering.N22.Lower.Residual.B15.differentIntercept]
    norm_num [DiskCovering.N22.Lower.Residual.B15.differentIntercept, arcCap]

theorem b13_eight_seven_excluded_at (a : ArcPartition 13 7) (j : Fin 7)
    (hdomain : ∀ i, capacityDomain (oneMarked j markedDouble i) (a.usedArc i))
    (hcycle : 1 ≤ ∑ i, capacity (oneMarked j markedDouble i) (a.usedArc i)) : False := by
  refine exclude_priced a (oneMarked j markedDouble) (4) DiskCovering.N22.Lower.Residual.MarkedCounts.thirteenIntercept
    (by norm_num) hdomain ?_ hcycle ?_
  · intro i
    simp only [oneMarked]
    split_ifs <;> simp only [DiskCovering.N22.Lower.Residual.MarkedCounts.thirteenIntercept] <;>
      first
      | exact DiskCovering.N22.Lower.Residual.ScalarLines.mark13_F
      | exact DiskCovering.N22.Lower.Residual.MarkedLines.mark13_M
  · rw [sum_oneMarked j markedDouble DiskCovering.N22.Lower.Residual.MarkedCounts.thirteenIntercept]
    norm_num [DiskCovering.N22.Lower.Residual.MarkedCounts.thirteenIntercept, arcCap]

theorem b14_seven_excluded_at (a : ArcPartition 14 7) (j l : Fin 7) (hne : j ≠ l)
    (hdomain : ∀ i, capacityDomain (twoMarked j l markedSingle markedSingle i) (a.usedArc i))
    (hcycle : 1 ≤ ∑ i, capacity (twoMarked j l markedSingle markedSingle i) (a.usedArc i)) : False := by
  refine exclude_priced a (twoMarked j l markedSingle markedSingle) (9 / 10) DiskCovering.N22.Lower.Residual.B15.sevenIntercept
    (by norm_num) hdomain ?_ hcycle ?_
  · intro i
    simp only [twoMarked]
    split_ifs <;> simp only [DiskCovering.N22.Lower.Residual.B15.sevenIntercept] <;>
      first
      | exact DiskCovering.N22.Lower.Residual.ScalarLines.mark7_F
      | exact DiskCovering.N22.Lower.Residual.MarkedLines.mark7_J
  · rw [sum_twoMarked j l hne markedSingle markedSingle DiskCovering.N22.Lower.Residual.B15.sevenIntercept]
    norm_num [DiskCovering.N22.Lower.Residual.B15.sevenIntercept, arcCap]

theorem b14_eight_excluded_at (a : ArcPartition 14 8) (j l : Fin 8) (hne : j ≠ l)
    (hdomain : ∀ i, capacityDomain (twoMarked j l markedSingle markedSingle i) (a.usedArc i))
    (hcycle : 1 ≤ ∑ i, capacity (twoMarked j l markedSingle markedSingle i) (a.usedArc i)) : False := by
  refine exclude_priced a (twoMarked j l markedSingle markedSingle) (9 / 5) DiskCovering.N22.Lower.Residual.MarkedCounts.fourteenIntercept
    (by norm_num) hdomain ?_ hcycle ?_
  · intro i
    simp only [twoMarked]
    split_ifs <;> simp only [DiskCovering.N22.Lower.Residual.MarkedCounts.fourteenIntercept] <;>
      first
      | exact DiskCovering.N22.Lower.Residual.ScalarLines.mark14_F
      | exact DiskCovering.N22.Lower.Residual.MarkedLines.mark14_J
  · rw [sum_twoMarked j l hne markedSingle markedSingle DiskCovering.N22.Lower.Residual.MarkedCounts.fourteenIntercept]
    norm_num [DiskCovering.N22.Lower.Residual.MarkedCounts.fourteenIntercept, arcCap]

end

end DiskCovering.N22.Lower.Residual.RoleConsumers

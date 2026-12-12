module

public import DiskCovering.N22.Lower.Residual.D2D4Lines

@[expose] public section

/-! The four scalar D2 roles and seven scalar D4 roles are excluded on the
same owner-arc data. E/N radial roles are intentionally not included here.
G_mark remains the whole G function, with the incident-owner domain T ≤ 3. -/

namespace DiskCovering.N22.Lower.Residual.D2D4Scalar

open scoped BigOperators
open CapacityKind
noncomputable section

def d2_p4_intercept : CapacityKind → ℝ
  | single => (444318949 / 1000000000)
  | repeated => (505542981 / 1000000000)
  | markedSingle => 0
  | markedDouble => (58237819 / 200000000)
  | markedRepeated => ((DiskCovering.N22.Lower.Residual.MarkedRepeated.zeroCap + 4 * (29267 / 1000000) : ℚ) : ℝ)

def d2_p3_intercept : CapacityKind → ℝ
  | single => (363876137 / 1000000000)
  | repeated => (42550771 / 100000000)
  | markedSingle => 0
  | markedDouble => 0
  | markedRepeated => ((DiskCovering.N22.Lower.Residual.MarkedRepeated.zeroCap + 3 * (29267 / 1000000) : ℚ) : ℝ)

def d4_p1_intercept : CapacityKind → ℝ
  | single => (105209779 / 500000000)
  | repeated => (274680831 / 1000000000)
  | markedSingle => 0
  | markedDouble => (217728231 / 1000000000)
  | markedRepeated => ((DiskCovering.N22.Lower.Residual.MarkedRepeated.zeroCap + 1 * (29267 / 1000000) : ℚ) : ℝ)

def d4_p15_intercept : CapacityKind → ℝ
  | single => (246222733 / 1000000000)
  | repeated => (154685167 / 500000000)
  | markedSingle => (70749869 / 500000000)
  | markedDouble => 0
  | markedRepeated => ((DiskCovering.N22.Lower.Residual.MarkedRepeated.zeroCap + (3 / 2) * (29267 / 1000000) : ℚ) : ℝ)

def d2_seven_origin_double_kinds : Fin 7 → CapacityKind :=
  ![single, single, single, single, single, repeated, markedDouble]

theorem d2_seven_origin_double_budget :
    (∑ i, d2_p4_intercept (d2_seven_origin_double_kinds i)) -
      (4 : ℝ) * (1 - 6 * arcCap) = (974326917 / 1000000000) := by
  norm_num [d2_seven_origin_double_kinds, d2_p4_intercept, DiskCovering.N22.Lower.Residual.MarkedRepeated.zeroCap,
    Fin.sum_univ_succ, arcCap]

theorem d2_seven_origin_double_excluded (a : ArcPartition 13 7)
    (hdomain : ∀ i, capacityDomain (d2_seven_origin_double_kinds i) (a.usedArc i))
    (hcycle : 1 ≤ ∑ i, capacity (d2_seven_origin_double_kinds i) (a.usedArc i)) : False := by
  refine exclude_priced a d2_seven_origin_double_kinds 4 d2_p4_intercept
    (by norm_num) hdomain ?_ hcycle ?_
  · intro i
    fin_cases i <;> simp [d2_seven_origin_double_kinds, d2_p4_intercept] <;>
      first
      | exact DiskCovering.N22.Lower.Residual.D2D4Lines.d2_p4_F
      | exact DiskCovering.N22.Lower.Residual.D2D4Lines.d2_p4_G
      | exact DiskCovering.N22.Lower.Residual.D2D4Lines.d2_p4_M
  · norm_num [d2_seven_origin_double_kinds, d2_p4_intercept, DiskCovering.N22.Lower.Residual.MarkedRepeated.zeroCap,
      Fin.sum_univ_succ, arcCap]

def d2_seven_origin_triple_kinds : Fin 7 → CapacityKind :=
  ![single, single, single, single, single, single, markedRepeated]

theorem d2_seven_origin_triple_budget :
    (∑ i, d2_p3_intercept (d2_seven_origin_triple_kinds i)) -
      (3 : ℝ) * (1 - 6 * arcCap) = (1219164079365561 / 1250000000000000) := by
  norm_num [d2_seven_origin_triple_kinds, d2_p3_intercept, DiskCovering.N22.Lower.Residual.MarkedRepeated.zeroCap,
    Fin.sum_univ_succ, arcCap]

theorem d2_seven_origin_triple_excluded (a : ArcPartition 13 7)
    (hdomain : ∀ i, capacityDomain (d2_seven_origin_triple_kinds i) (a.usedArc i))
    (hcycle : 1 ≤ ∑ i, capacity (d2_seven_origin_triple_kinds i) (a.usedArc i)) : False := by
  refine exclude_priced a d2_seven_origin_triple_kinds 3 d2_p3_intercept
    (by norm_num) hdomain ?_ hcycle ?_
  · intro i
    fin_cases i <;> simp [d2_seven_origin_triple_kinds, d2_p3_intercept] <;>
      first
      | exact DiskCovering.N22.Lower.Residual.D2D4Lines.d2_p3_F
      | simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, one_mul] using DiskCovering.N22.Lower.Residual.MarkedRepeated.line 3 (by norm_num)
  · norm_num [d2_seven_origin_triple_kinds, d2_p3_intercept, DiskCovering.N22.Lower.Residual.MarkedRepeated.zeroCap,
      Fin.sum_univ_succ, arcCap]

def d2_six_origin_double_kinds : Fin 6 → CapacityKind :=
  ![single, single, single, repeated, repeated, markedDouble]

theorem d2_six_origin_double_budget :
    (∑ i, d2_p4_intercept (d2_six_origin_double_kinds i)) -
      (4 : ℝ) * (1 - 7 * arcCap) = (57327001 / 62500000) := by
  norm_num [d2_six_origin_double_kinds, d2_p4_intercept, DiskCovering.N22.Lower.Residual.MarkedRepeated.zeroCap,
    Fin.sum_univ_succ, arcCap]

theorem d2_six_origin_double_excluded (a : ArcPartition 13 6)
    (hdomain : ∀ i, capacityDomain (d2_six_origin_double_kinds i) (a.usedArc i))
    (hcycle : 1 ≤ ∑ i, capacity (d2_six_origin_double_kinds i) (a.usedArc i)) : False := by
  refine exclude_priced a d2_six_origin_double_kinds 4 d2_p4_intercept
    (by norm_num) hdomain ?_ hcycle ?_
  · intro i
    fin_cases i <;> simp [d2_six_origin_double_kinds, d2_p4_intercept] <;>
      first
      | exact DiskCovering.N22.Lower.Residual.D2D4Lines.d2_p4_F
      | exact DiskCovering.N22.Lower.Residual.D2D4Lines.d2_p4_G
      | exact DiskCovering.N22.Lower.Residual.D2D4Lines.d2_p4_M
  · norm_num [d2_six_origin_double_kinds, d2_p4_intercept, DiskCovering.N22.Lower.Residual.MarkedRepeated.zeroCap,
      Fin.sum_univ_succ, arcCap]

def d2_six_origin_large_kinds : Fin 6 → CapacityKind :=
  ![single, single, single, single, repeated, markedRepeated]

theorem d2_six_origin_large_budget :
    (∑ i, d2_p3_intercept (d2_six_origin_large_kinds i)) -
      (3 : ℝ) * (1 - 7 * arcCap) = (1146983389365561 / 1250000000000000) := by
  norm_num [d2_six_origin_large_kinds, d2_p3_intercept, DiskCovering.N22.Lower.Residual.MarkedRepeated.zeroCap,
    Fin.sum_univ_succ, arcCap]

theorem d2_six_origin_large_excluded (a : ArcPartition 13 6)
    (hdomain : ∀ i, capacityDomain (d2_six_origin_large_kinds i) (a.usedArc i))
    (hcycle : 1 ≤ ∑ i, capacity (d2_six_origin_large_kinds i) (a.usedArc i)) : False := by
  refine exclude_priced a d2_six_origin_large_kinds 3 d2_p3_intercept
    (by norm_num) hdomain ?_ hcycle ?_
  · intro i
    fin_cases i <;> simp [d2_six_origin_large_kinds, d2_p3_intercept] <;>
      first
      | exact DiskCovering.N22.Lower.Residual.D2D4Lines.d2_p3_F
      | exact DiskCovering.N22.Lower.Residual.D2D4Lines.d2_p3_G
      | simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, one_mul] using DiskCovering.N22.Lower.Residual.MarkedRepeated.line 3 (by norm_num)
  · norm_num [d2_six_origin_large_kinds, d2_p3_intercept, DiskCovering.N22.Lower.Residual.MarkedRepeated.zeroCap,
      Fin.sum_univ_succ, arcCap]

def d4_seven_two_singles_kinds : Fin 7 → CapacityKind :=
  ![single, single, single, single, repeated, markedSingle, markedSingle]

theorem d4_seven_two_singles_budget :
    (∑ i, d4_p15_intercept (d4_seven_two_singles_kinds i)) -
      ((3 / 2) : ℝ) * (1 - 7 * arcCap) = (29156587 / 31250000) := by
  norm_num [d4_seven_two_singles_kinds, d4_p15_intercept, DiskCovering.N22.Lower.Residual.MarkedRepeated.zeroCap,
    Fin.sum_univ_succ, arcCap]

theorem d4_seven_two_singles_excluded (a : ArcPartition 14 7)
    (hdomain : ∀ i, capacityDomain (d4_seven_two_singles_kinds i) (a.usedArc i))
    (hcycle : 1 ≤ ∑ i, capacity (d4_seven_two_singles_kinds i) (a.usedArc i)) : False := by
  refine exclude_priced a d4_seven_two_singles_kinds (3 / 2) d4_p15_intercept
    (by norm_num) hdomain ?_ hcycle ?_
  · intro i
    fin_cases i <;> simp [d4_seven_two_singles_kinds, d4_p15_intercept] <;>
      first
      | exact DiskCovering.N22.Lower.Residual.D2D4Lines.d4_p15_F
      | exact DiskCovering.N22.Lower.Residual.D2D4Lines.d4_p15_G
      | exact DiskCovering.N22.Lower.Residual.D2D4Lines.d4_p15_J
  · norm_num [d4_seven_two_singles_kinds, d4_p15_intercept, DiskCovering.N22.Lower.Residual.MarkedRepeated.zeroCap,
      Fin.sum_univ_succ, arcCap]

def d4_six_triple_same_kinds : Fin 6 → CapacityKind :=
  ![single, single, single, single, single, markedRepeated]

theorem d4_six_triple_same_budget :
    (∑ i, d4_p1_intercept (d4_six_triple_same_kinds i)) -
      (1 : ℝ) * (1 - 8 * arcCap) = (1213297739365561 / 1250000000000000) := by
  norm_num [d4_six_triple_same_kinds, d4_p1_intercept, DiskCovering.N22.Lower.Residual.MarkedRepeated.zeroCap,
    Fin.sum_univ_succ, arcCap]

theorem d4_six_triple_same_excluded (a : ArcPartition 14 6)
    (hdomain : ∀ i, capacityDomain (d4_six_triple_same_kinds i) (a.usedArc i))
    (hcycle : 1 ≤ ∑ i, capacity (d4_six_triple_same_kinds i) (a.usedArc i)) : False := by
  refine exclude_priced a d4_six_triple_same_kinds 1 d4_p1_intercept
    (by norm_num) hdomain ?_ hcycle ?_
  · intro i
    fin_cases i <;> simp [d4_six_triple_same_kinds, d4_p1_intercept] <;>
      first
      | exact DiskCovering.N22.Lower.Residual.D2D4Lines.d4_p1_F
      | simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, one_mul] using DiskCovering.N22.Lower.Residual.MarkedRepeated.line 1 (by norm_num)
  · norm_num [d4_six_triple_same_kinds, d4_p1_intercept, DiskCovering.N22.Lower.Residual.MarkedRepeated.zeroCap,
      Fin.sum_univ_succ, arcCap]

def d4_six_triple_two_singles_kinds : Fin 6 → CapacityKind :=
  ![single, single, single, repeated, markedSingle, markedSingle]

theorem d4_six_triple_two_singles_budget :
    (∑ i, d4_p15_intercept (d4_six_triple_two_singles_kinds i)) -
      ((3 / 2) : ℝ) * (1 - 8 * arcCap) = (809038057 / 1000000000) := by
  norm_num [d4_six_triple_two_singles_kinds, d4_p15_intercept, DiskCovering.N22.Lower.Residual.MarkedRepeated.zeroCap,
    Fin.sum_univ_succ, arcCap]

theorem d4_six_triple_two_singles_excluded (a : ArcPartition 14 6)
    (hdomain : ∀ i, capacityDomain (d4_six_triple_two_singles_kinds i) (a.usedArc i))
    (hcycle : 1 ≤ ∑ i, capacity (d4_six_triple_two_singles_kinds i) (a.usedArc i)) : False := by
  refine exclude_priced a d4_six_triple_two_singles_kinds (3 / 2) d4_p15_intercept
    (by norm_num) hdomain ?_ hcycle ?_
  · intro i
    fin_cases i <;> simp [d4_six_triple_two_singles_kinds, d4_p15_intercept] <;>
      first
      | exact DiskCovering.N22.Lower.Residual.D2D4Lines.d4_p15_F
      | exact DiskCovering.N22.Lower.Residual.D2D4Lines.d4_p15_G
      | exact DiskCovering.N22.Lower.Residual.D2D4Lines.d4_p15_J
  · norm_num [d4_six_triple_two_singles_kinds, d4_p15_intercept, DiskCovering.N22.Lower.Residual.MarkedRepeated.zeroCap,
      Fin.sum_univ_succ, arcCap]

def d4_six_triple_single_kinds : Fin 6 → CapacityKind :=
  ![single, single, single, single, markedRepeated, markedSingle]

theorem d4_six_triple_single_budget :
    (∑ i, d4_p15_intercept (d4_six_triple_single_kinds i)) -
      ((3 / 2) : ℝ) * (1 - 8 * arcCap) = (1106955734365561 / 1250000000000000) := by
  norm_num [d4_six_triple_single_kinds, d4_p15_intercept, DiskCovering.N22.Lower.Residual.MarkedRepeated.zeroCap,
    Fin.sum_univ_succ, arcCap]

theorem d4_six_triple_single_excluded (a : ArcPartition 14 6)
    (hdomain : ∀ i, capacityDomain (d4_six_triple_single_kinds i) (a.usedArc i))
    (hcycle : 1 ≤ ∑ i, capacity (d4_six_triple_single_kinds i) (a.usedArc i)) : False := by
  refine exclude_priced a d4_six_triple_single_kinds (3 / 2) d4_p15_intercept
    (by norm_num) hdomain ?_ hcycle ?_
  · intro i
    fin_cases i <;> simp [d4_six_triple_single_kinds, d4_p15_intercept] <;>
      first
      | exact DiskCovering.N22.Lower.Residual.D2D4Lines.d4_p15_F
      | exact DiskCovering.N22.Lower.Residual.D2D4Lines.d4_p15_J
      | simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, one_mul] using DiskCovering.N22.Lower.Residual.MarkedRepeated.line (3 / 2) (by norm_num)
  · norm_num [d4_six_triple_single_kinds, d4_p15_intercept, DiskCovering.N22.Lower.Residual.MarkedRepeated.zeroCap,
      Fin.sum_univ_succ, arcCap]

def d4_six_two_doubles_same_kinds : Fin 6 → CapacityKind :=
  ![single, single, single, single, repeated, markedDouble]

theorem d4_six_two_doubles_same_budget :
    (∑ i, d4_p1_intercept (d4_six_two_doubles_same_kinds i)) -
      (1 : ℝ) * (1 - 8 * arcCap) = (493043663 / 500000000) := by
  norm_num [d4_six_two_doubles_same_kinds, d4_p1_intercept, DiskCovering.N22.Lower.Residual.MarkedRepeated.zeroCap,
    Fin.sum_univ_succ, arcCap]

theorem d4_six_two_doubles_same_excluded (a : ArcPartition 14 6)
    (hdomain : ∀ i, capacityDomain (d4_six_two_doubles_same_kinds i) (a.usedArc i))
    (hcycle : 1 ≤ ∑ i, capacity (d4_six_two_doubles_same_kinds i) (a.usedArc i)) : False := by
  refine exclude_priced a d4_six_two_doubles_same_kinds 1 d4_p1_intercept
    (by norm_num) hdomain ?_ hcycle ?_
  · intro i
    fin_cases i <;> simp [d4_six_two_doubles_same_kinds, d4_p1_intercept] <;>
      first
      | exact DiskCovering.N22.Lower.Residual.D2D4Lines.d4_p1_F
      | exact DiskCovering.N22.Lower.Residual.D2D4Lines.d4_p1_G
      | exact DiskCovering.N22.Lower.Residual.D2D4Lines.d4_p1_M
  · norm_num [d4_six_two_doubles_same_kinds, d4_p1_intercept, DiskCovering.N22.Lower.Residual.MarkedRepeated.zeroCap,
      Fin.sum_univ_succ, arcCap]

def d4_six_two_doubles_two_singles_kinds : Fin 6 → CapacityKind :=
  ![single, single, repeated, repeated, markedSingle, markedSingle]

theorem d4_six_two_doubles_two_singles_budget :
    (∑ i, d4_p15_intercept (d4_six_two_doubles_two_singles_kinds i)) -
      ((3 / 2) : ℝ) * (1 - 8 * arcCap) = (436092829 / 500000000) := by
  norm_num [d4_six_two_doubles_two_singles_kinds, d4_p15_intercept, DiskCovering.N22.Lower.Residual.MarkedRepeated.zeroCap,
    Fin.sum_univ_succ, arcCap]

theorem d4_six_two_doubles_two_singles_excluded (a : ArcPartition 14 6)
    (hdomain : ∀ i, capacityDomain (d4_six_two_doubles_two_singles_kinds i) (a.usedArc i))
    (hcycle : 1 ≤ ∑ i, capacity (d4_six_two_doubles_two_singles_kinds i) (a.usedArc i)) : False := by
  refine exclude_priced a d4_six_two_doubles_two_singles_kinds (3 / 2) d4_p15_intercept
    (by norm_num) hdomain ?_ hcycle ?_
  · intro i
    fin_cases i <;> simp [d4_six_two_doubles_two_singles_kinds, d4_p15_intercept] <;>
      first
      | exact DiskCovering.N22.Lower.Residual.D2D4Lines.d4_p15_F
      | exact DiskCovering.N22.Lower.Residual.D2D4Lines.d4_p15_G
      | exact DiskCovering.N22.Lower.Residual.D2D4Lines.d4_p15_J
  · norm_num [d4_six_two_doubles_two_singles_kinds, d4_p15_intercept, DiskCovering.N22.Lower.Residual.MarkedRepeated.zeroCap,
      Fin.sum_univ_succ, arcCap]

def d4_six_double_single_kinds : Fin 6 → CapacityKind :=
  ![single, single, single, repeated, markedRepeated, markedSingle]

theorem d4_six_double_single_budget :
    (∑ i, d4_p15_intercept (d4_six_double_single_kinds i)) -
      ((3 / 2) : ℝ) * (1 - 8 * arcCap) = (1185890235615561 / 1250000000000000) := by
  norm_num [d4_six_double_single_kinds, d4_p15_intercept, DiskCovering.N22.Lower.Residual.MarkedRepeated.zeroCap,
    Fin.sum_univ_succ, arcCap]

theorem d4_six_double_single_excluded (a : ArcPartition 14 6)
    (hdomain : ∀ i, capacityDomain (d4_six_double_single_kinds i) (a.usedArc i))
    (hcycle : 1 ≤ ∑ i, capacity (d4_six_double_single_kinds i) (a.usedArc i)) : False := by
  refine exclude_priced a d4_six_double_single_kinds (3 / 2) d4_p15_intercept
    (by norm_num) hdomain ?_ hcycle ?_
  · intro i
    fin_cases i <;> simp [d4_six_double_single_kinds, d4_p15_intercept] <;>
      first
      | exact DiskCovering.N22.Lower.Residual.D2D4Lines.d4_p15_F
      | exact DiskCovering.N22.Lower.Residual.D2D4Lines.d4_p15_G
      | exact DiskCovering.N22.Lower.Residual.D2D4Lines.d4_p15_J
      | simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, one_mul] using DiskCovering.N22.Lower.Residual.MarkedRepeated.line (3 / 2) (by norm_num)
  · norm_num [d4_six_double_single_kinds, d4_p15_intercept, DiskCovering.N22.Lower.Residual.MarkedRepeated.zeroCap,
      Fin.sum_univ_succ, arcCap]

end

end DiskCovering.N22.Lower.Residual.D2D4Scalar

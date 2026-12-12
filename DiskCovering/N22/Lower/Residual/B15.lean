module

public import DiskCovering.N22.Lower.Residual.ScalarBudget
public import DiskCovering.N22.Lower.Residual.ScalarLines
public import DiskCovering.N22.Lower.Residual.MarkedLines

@[expose] public section

/-!
# The three marked B = 15 scalar exclusions

These are exact consumers of global analytic support lines and actual arc
partitions.  They do not claim that either analytic concavity or transport
from an arbitrary covering has already been proved.
-/

namespace DiskCovering.N22.Lower.Residual.B15

open scoped BigOperators
open CapacityKind

noncomputable section

def sevenKinds : Fin 7 → CapacityKind :=
  ![single, single, single, single, single, markedSingle, markedSingle]

def sameKinds : Fin 6 → CapacityKind :=
  ![single, single, single, single, single, markedDouble]

def differentKinds : Fin 6 → CapacityKind :=
  ![single, single, single, single, repeated, markedSingle]

def sevenIntercept : CapacityKind → ℝ
  | single => 1019557 / 5000000
  | markedSingle => 64943 / 500000
  | _ => 0

def sameIntercept : CapacityKind → ℝ
  | single => 472209 / 2500000
  | markedDouble => 1061777 / 5000000
  | _ => 0

def differentIntercept : CapacityKind → ℝ
  | single => 487117 / 2500000
  | repeated => 2597543 / 10000000
  | markedSingle => 318989 / 2500000
  | _ => 0

theorem seven_budget :
    (∑ i, sevenIntercept (sevenKinds i)) -
      (9 / 10 : ℝ) * (1 - 8 * arcCap) = 603830643 / 625000000 := by
  norm_num [sevenKinds, sevenIntercept, Fin.sum_univ_succ, arcCap]

theorem same_budget :
    (∑ i, sameIntercept (sameKinds i)) -
      (16 / 25 : ℝ) * (1 - 9 * arcCap) = 3081916947 / 3125000000 := by
  norm_num [sameKinds, sameIntercept, Fin.sum_univ_succ, arcCap]

theorem different_budget :
    (∑ i, differentIntercept (differentKinds i)) -
      (3 / 4 : ℝ) * (1 - 9 * arcCap) = 966862127 / 1000000000 := by
  norm_num [differentKinds, differentIntercept, Fin.sum_univ_succ, arcCap]

/-- Seven distinct owners: the two owners incident with the origin-covering
cycle vertex are marked once each. -/
theorem seven_impossible (a : ArcPartition 15 7)
    (hF : CapacityLine single (9 / 10) (1019557 / 5000000))
    (hJ : CapacityLine markedSingle (9 / 10) (64943 / 500000))
    (hdomain : ∀ i, capacityDomain (sevenKinds i) (a.usedArc i))
    (hcycle : 1 ≤ ∑ i, capacity (sevenKinds i) (a.usedArc i)) : False := by
  refine exclude_priced a sevenKinds (9 / 10) sevenIntercept
    (by norm_num) hdomain ?_ hcycle ?_
  · intro i
    fin_cases i <;> simp [sevenKinds, sevenIntercept] <;> first | exact hF | exact hJ
  · norm_num [sevenKinds, sevenIntercept, Fin.sum_univ_succ, arcCap]

/-- Six distinct owners, and the two incident edges have the same owner.
The repeated owner has a single marked-double budget and a single arc. -/
theorem same_impossible (a : ArcPartition 15 6)
    (hF : CapacityLine single (16 / 25) (472209 / 2500000))
    (hM : CapacityLine markedDouble (16 / 25) (1061777 / 5000000))
    (hdomain : ∀ i, capacityDomain (sameKinds i) (a.usedArc i))
    (hcycle : 1 ≤ ∑ i, capacity (sameKinds i) (a.usedArc i)) : False := by
  refine exclude_priced a sameKinds (16 / 25) sameIntercept
    (by norm_num) hdomain ?_ hcycle ?_
  · intro i
    fin_cases i <;> simp [sameKinds, sameIntercept] <;> first | exact hF | exact hM
  · norm_num [sameKinds, sameIntercept, Fin.sum_univ_succ, arcCap]

/-- Six distinct owners, with different incident owners.  The unique
repeated owner is charged by G and one single incident owner by J. -/
theorem different_impossible (a : ArcPartition 15 6)
    (hF : CapacityLine single (3 / 4) (487117 / 2500000))
    (hG : CapacityLine repeated (3 / 4) (2597543 / 10000000))
    (hJ : CapacityLine markedSingle (3 / 4) (318989 / 2500000))
    (hdomain : ∀ i, capacityDomain (differentKinds i) (a.usedArc i))
    (hcycle : 1 ≤ ∑ i, capacity (differentKinds i) (a.usedArc i)) : False := by
  refine exclude_priced a differentKinds (3 / 4) differentIntercept
    (by norm_num) hdomain ?_ hcycle ?_
  · intro i
    fin_cases i <;> simp [differentKinds, differentIntercept] <;>
      first | exact hF | exact hG | exact hJ
  · norm_num [differentKinds, differentIntercept, Fin.sum_univ_succ, arcCap]

/-- The ordinary F lines are supplied by their actual exact certificates. -/
theorem seven_impossible_of_marked_line (a : ArcPartition 15 7)
    (hJ : CapacityLine markedSingle (9 / 10) (64943 / 500000))
    (hdomain : ∀ i, capacityDomain (sevenKinds i) (a.usedArc i))
    (hcycle : 1 ≤ ∑ i, capacity (sevenKinds i) (a.usedArc i)) : False :=
  seven_impossible a DiskCovering.N22.Lower.Residual.ScalarLines.mark7_F hJ hdomain hcycle

theorem same_impossible_of_marked_line (a : ArcPartition 15 6)
    (hM : CapacityLine markedDouble (16 / 25) (1061777 / 5000000))
    (hdomain : ∀ i, capacityDomain (sameKinds i) (a.usedArc i))
    (hcycle : 1 ≤ ∑ i, capacity (sameKinds i) (a.usedArc i)) : False :=
  same_impossible a DiskCovering.N22.Lower.Residual.ScalarLines.mark6same_F hM hdomain hcycle

theorem different_impossible_of_marked_line (a : ArcPartition 15 6)
    (hJ : CapacityLine markedSingle (3 / 4) (318989 / 2500000))
    (hdomain : ∀ i, capacityDomain (differentKinds i) (a.usedArc i))
    (hcycle : 1 ≤ ∑ i, capacity (differentKinds i) (a.usedArc i)) : False :=
  different_impossible a DiskCovering.N22.Lower.Residual.ScalarLines.mark6different_F DiskCovering.N22.Lower.Residual.ScalarLines.mark6different_G
    hJ hdomain hcycle

/-- Complete scalar B15 exclusion for seven distinct actual support owners.
Only the transport of the actual marked winding capacity is an input. -/
theorem seven_excluded (a : ArcPartition 15 7)
    (hdomain : ∀ i, capacityDomain (sevenKinds i) (a.usedArc i))
    (hcycle : 1 ≤ ∑ i, capacity (sevenKinds i) (a.usedArc i)) : False :=
  seven_impossible_of_marked_line a DiskCovering.N22.Lower.Residual.MarkedLines.mark7_J hdomain hcycle

theorem same_excluded (a : ArcPartition 15 6)
    (hdomain : ∀ i, capacityDomain (sameKinds i) (a.usedArc i))
    (hcycle : 1 ≤ ∑ i, capacity (sameKinds i) (a.usedArc i)) : False :=
  same_impossible_of_marked_line a DiskCovering.N22.Lower.Residual.MarkedLines.mark6same_M hdomain hcycle

theorem different_excluded (a : ArcPartition 15 6)
    (hdomain : ∀ i, capacityDomain (differentKinds i) (a.usedArc i))
    (hcycle : 1 ≤ ∑ i, capacity (differentKinds i) (a.usedArc i)) : False :=
  different_impossible_of_marked_line a DiskCovering.N22.Lower.Residual.MarkedLines.mark6different_J hdomain hcycle

end

end DiskCovering.N22.Lower.Residual.B15

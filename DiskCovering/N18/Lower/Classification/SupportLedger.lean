module

public import DiskCovering.N18.Lower.Classification.SupportLedgerData
public import DiskCovering.N18.Lower.Classification.SupportLedgerLow
public import DiskCovering.N18.Lower.Classification.SupportLedgerHigh
public import DiskCovering.N18.Lower.Classification.CapacityData
public import DiskCovering.N18.Lower.Classification.StructureArithmetic
meta import DiskCovering.N18.Lower.Classification.SupportLedgerData
meta import DiskCovering.N18.Lower.Classification.SupportLedgerLow
meta import DiskCovering.N18.Lower.Classification.SupportLedgerHigh
meta import DiskCovering.N18.Lower.Classification.StructureArithmetic

@[expose] public section

/-!
Four globally valid affine bounds suffice for the complete F/G count ledger.

Each affine bound holds on the entire physical F domain. The final finite
check ranges over integer counts and uses the bounds on the actual angles.
-/

namespace DiskCovering.N18.Lower.Classification.SupportLedger
open Root (arcCapA)

open scoped BigOperators
open DiskCovering.N18.Lower.Classification.Capacity

def linePrice : Fin 4 → ℚ := ![0,7/10,3/2,2]
def lineIntercept : Fin 4 → ℚ := ![12151/50000,129/500,3053/10000,173/500]

theorem linePrice_nonneg (line : Fin 4) : 0≤linePrice line := by
  fin_cases line <;> norm_num [linePrice]

theorem line_support (line : Fin 4) (a : ℝ) (ha : a∈domain .F) :
    value .F a+(linePrice line : ℝ)*a<(lineIntercept line : ℝ) := by
  fin_cases line
  · simpa [linePrice,lineIntercept] using DiskCovering.N18.Lower.Classification.SupportLedgerData.F_global_upper a ha
  · simpa [linePrice,lineIntercept] using DiskCovering.N18.Lower.Classification.SupportLedgerLow.support a ha
  · simpa [linePrice,lineIntercept] using DiskCovering.N18.Lower.Classification.CapacityData.line0_sound a ha
  · simpa [linePrice,lineIntercept] using DiskCovering.N18.Lower.Classification.SupportLedgerHigh.support a ha

/-- The selected owners are a set, so their boundary responsibility is
charged once. `k-K` bounds the number of repeated owners; it is not the
number of their edge occurrences. -/
def countBound (B k K : ℕ) (line : Fin 4) : ℚ :=
  (K : ℚ)*lineIntercept line-
    linePrice line*(1-((B : ℚ)-(K : ℚ))*arcCapA)+((k : ℚ)-(K : ℚ))/15

def Retained (B k K : ℕ) : Prop :=
  (B=11 ∧ k=6 ∧ K=6) ∨
  (B=11 ∧ k=7 ∧ K=6) ∨
  (B=11 ∧ k=7 ∧ K=7) ∨
  (B=12 ∧ k=5 ∧ K=5) ∨
  (B=12 ∧ k=6 ∧ K=5) ∨
  (B=12 ∧ k=6 ∧ K=6) ∨
  (B=13 ∧ k=5 ∧ K=5)

instance (B k K : ℕ) : Decidable (Retained B k K) := by
  unfold Retained
  infer_instance

/-- All 65 physically possible count triples are examined. Exactly seven
survive; each of the other 58 has one explicit rational separating line. -/
theorem exact_count_check : ∀ B k K : Fin 19,
    11≤B.val → 3≤k.val → B.val+k.val≤18 →
    1≤K.val → K.val≤k.val →
    Retained B.val k.val K.val ∨
      ∃ line : Fin 4, countBound B.val k.val K.val line≤1 := by
  native_decide

theorem classify_counts {B k K : ℕ}
    (hB : 11≤B) (hk : 3≤k) (htotal : B+k≤18)
    (hK : 1≤K) (hKk : K≤k)
    (hbound : ∀ line : Fin 4, (1 : ℝ)<(countBound B k K line : ℝ)) :
    Retained B k K := by
  let B' : Fin 19 := ⟨B,by omega⟩
  let k' : Fin 19 := ⟨k,by omega⟩
  let K' : Fin 19 := ⟨K,by omega⟩
  rcases exact_count_check B' k' K' hB hk htotal hK hKk with hr | he
  · exact hr
  · obtain ⟨line,hl⟩ := he
    have hlR : (countBound B k K line : ℝ)≤1 := by exact_mod_cast hl
    exact False.elim ((not_lt_of_ge hlR) (hbound line))

theorem preliminary_of_retained {B k K : ℕ} (h : Retained B k K) :
    (B=11 ∧ 6≤k) ∨ (B=12 ∧ 5≤k) ∨ (B=13 ∧ 5≤k) := by
  rcases h with h | h | h | h | h | h | h <;> omega

theorem six_guards_of_retained {B k K : ℕ} (h : Retained B k K)
    (hB : B=11) : 6≤K := by
  rcases h with h | h | h | h | h | h | h <;> omega

theorem five_guards_of_retained {B k K : ℕ} (h : Retained B k K) : 5≤K := by
  rcases h with h | h | h | h | h | h | h <;> omega

/-- The continuous resource and cap inequalities imply strict separation
from each of the four rational count bounds. -/
theorem strict_count_bound {B k : ℕ}
    (arc : Fin B → ℝ) (selected : Finset (Fin B))
    (hne : selected.Nonempty)
    (hdom : ∀ i∈selected, arc i∈domain .F)
    (hresource : 1-((B : ℝ)-(selected.card : ℝ))*(arcCapA : ℝ)≤
      ∑ i∈selected, arc i)
    (hcover : 1≤(∑ i∈selected, value .F (arc i))+
      ((k : ℝ)-(selected.card : ℝ))/15)
    (line : Fin 4) : (1 : ℝ)<(countBound B k selected.card line : ℝ) := by
  classical
  obtain ⟨i0,hi0⟩ := hne
  have hsum : (∑ i∈selected, (value .F (arc i)+(linePrice line : ℝ)*arc i))<
      ∑ _i∈selected, (lineIntercept line : ℝ) := by
    apply Finset.sum_lt_sum
    · intro i hi
      exact (line_support line (arc i) (hdom i hi)).le
    · exact ⟨i0,hi0,line_support line (arc i0) (hdom i0 hi0)⟩
  have hp : (0 : ℝ)≤(linePrice line : ℝ) := by exact_mod_cast linePrice_nonneg line
  have hpay := mul_le_mul_of_nonneg_left hresource hp
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcast : (countBound B k selected.card line : ℝ)=
      (selected.card : ℝ)*(lineIntercept line : ℝ)-
      (linePrice line : ℝ)*(1-((B : ℝ)-(selected.card : ℝ))*(arcCapA : ℝ))+
      ((k : ℝ)-(selected.card : ℝ))/15 := by
    norm_num [countBound]
  rw [hcast]
  linarith

end DiskCovering.N18.Lower.Classification.SupportLedger

module

public import DiskCovering.N20.Lower.Classification.SupportLineData
public import DiskCovering.N20.Lower.Classification.AffineBudget

@[expose] public section

/-! The fully evaluated global F/J lines consumed by the actual owner ledger.
No concavity, derivative, or global-support premise remains in these bounds.
-/

namespace DiskCovering.N20.Lower.Classification.SupportLineActual

open scoped BigOperators
open DiskCovering.N20.Lower.Classification.CapacityPoints DiskCovering.N20.Lower.Classification.SupportLines DiskCovering.N20.Lower.Classification.SupportLineData

theorem physical_le_arcUpper {a : ℝ} (ha : a ≤ Real.arcsin radiusUpper/Real.pi) :
    a ≤ arcUpper := by
  have hA0 : 0 ≤ arcUpper := by norm_num [arcUpper,arcUpperQ]
  have hAhalf : arcUpper ≤ 1/2 := by norm_num [arcUpper,arcUpperQ]
  have hu1 : radiusUpper ≤ 1 := by linarith [radiusUpper_lt_third]
  have hasin : Real.arcsin radiusUpper < Real.pi*arcUpper := by
    apply (Real.arcsin_lt_iff_lt_sin
      ⟨by linarith [radiusUpper_pos],hu1⟩
      (show Real.pi*arcUpper ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by
        constructor <;> nlinarith [Real.pi_pos])).2
    exact sin_arcUpper_gt_radiusUpper
  have hbound : Real.arcsin radiusUpper/Real.pi < arcUpper :=
    (div_lt_iff₀ Real.pi_pos).2 (by nlinarith only [hasin])
  exact ha.trans hbound.le

theorem line_bound (i : Fin 14) (a : ℝ) (ha0 : 0 ≤ a)
    (ha : a ≤ Real.arcsin radiusUpper/Real.pi)
    (hJ : (lines i).isJ = true → DiskCovering.N20.Lower.Classification.RepeatGap.radialT radiusUpper a ≤ 3) :
    value (lines i).isJ radiusUpper a + ((lines i).price : ℝ)*a <
      ((lines i).intercept : ℝ) :=
  DiskCovering.N20.Lower.Classification.SupportLines.check_sound (all_checked i) a ha0 ha (physical_le_arcUpper ha) hJ

theorem ledger_price_nonneg (i : Fin 10) : (0 : ℝ) ≤ (ledgerLine i).price := by
  have hc := all_checked ⟨i.val,by omega⟩
  unfold DiskCovering.N20.Lower.Classification.SupportLines.check at hc
  have h := (Bool.and_eq_true_iff.mp hc).1
  have hq : 0 ≤ (ledgerLine i).price := of_decide_eq_true h
  exact_mod_cast hq

theorem ledger_bound (i : Fin 10) (a : ℝ) (ha0 : 0 ≤ a)
    (ha : a ≤ Real.arcsin radiusUpper/Real.pi) :
    F radiusUpper a + ((ledgerLine i).price : ℝ)*a < ((ledgerLine i).intercept : ℝ) := by
  have h := line_bound ⟨i.val,by omega⟩ a ha0 ha (by
    intro hj
    have hh := ledger_isF i
    change (ledgerLine i).isJ = true at hj
    rw [hh] at hj
    cases hj)
  change value (ledgerLine i).isJ radiusUpper a + ((ledgerLine i).price : ℝ)*a <
    ((ledgerLine i).intercept : ℝ) at h
  rw [ledger_isF] at h
  exact h

theorem F_four (a : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ Real.arcsin radiusUpper/Real.pi) :
    F radiusUpper a + 4*a < 4817/10000 := by
  simpa [lines,DiskCovering.N20.Lower.Classification.SupportLines.value] using
    line_bound 10 a ha0 ha (by simp [lines])

theorem J_four (a : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ Real.arcsin radiusUpper/Real.pi)
    (hT : DiskCovering.N20.Lower.Classification.RepeatGap.radialT radiusUpper a ≤ 3) :
    J radiusUpper a + 4*a < 1903/5000 := by
  simpa [lines,DiskCovering.N20.Lower.Classification.SupportLines.value] using
    line_bound 11 a ha0 ha (fun _ => hT)

theorem F_three_halves (a : ℝ) (ha0 : 0 ≤ a)
    (ha : a ≤ Real.arcsin radiusUpper/Real.pi) :
    F radiusUpper a + (3/2)*a < 1361/5000 := by
  simpa [lines,DiskCovering.N20.Lower.Classification.SupportLines.value] using
    line_bound 12 a ha0 ha (by simp [lines])

theorem J_three_halves (a : ℝ) (ha0 : 0 ≤ a)
    (ha : a ≤ Real.arcsin radiusUpper/Real.pi)
    (hT : DiskCovering.N20.Lower.Classification.RepeatGap.radialT radiusUpper a ≤ 3) :
    J radiusUpper a + (3/2)*a < 2333/10000 := by
  simpa [lines,DiskCovering.N20.Lower.Classification.SupportLines.value] using
    line_bound 13 a ha0 ha (fun _ => hT)

/-- The finite ledger now needs only the genuine shadow-cover budgets for
the same selected physical owners.  All analytic F/G arithmetic is supplied
by the actual data and all-real theorems in this module. -/
theorem necessary_shape {B k : ℕ} (a : Fin B → ℝ) (S : Finset (Fin B))
    (hB0 : 12 ≤ B) (hB1 : B ≤ 14) (hk : 3 ≤ k) (hBk : B+k ≤ 20)
    (hS0 : 1 ≤ S.card) (hSk : S.card ≤ k)
    (ha0 : ∀ i, 0 ≤ a i) (ha : ∀ i, a i ≤ Real.arcsin radiusUpper/Real.pi)
    (hsum : ∑ i, a i = 1)
    (hsmall : S.card ≤ 2 → 1 ≤ (S.card : ℝ)*G radiusUpper 0)
    (hcapacity : 1 ≤ (∑ i ∈ S, F radiusUpper (a i))+((k-S.card : ℕ) : ℝ)/15) :
    DiskCovering.N20.Lower.Classification.CapacityLedger.Shape B k S.card := by
  classical
  have hSB : S.card ≤ B := by simpa using Finset.card_le_card (Finset.subset_univ S)
  by_contra hshape
  by_cases htwo : S.card ≤ 2
  · have hg := mul_lt_mul_of_pos_left actual_zeroG
      (show (0 : ℝ) < S.card by exact_mod_cast (show 0 < S.card by omega))
    have hq : (S.card : ℚ)*gZeroUpper < 1 := by
      interval_cases hcard : S.card <;> norm_num [gZeroUpper,hcard] at *
    have hr : (S.card : ℝ)*(gZeroUpper : ℝ) < 1 := by exact_mod_cast hq
    linarith [hsmall htwo]
  · obtain ⟨i,_,_,_,hstrict⟩ := ledger_covers ⟨B,by omega⟩ ⟨k,by omega⟩ ⟨S.card,by omega⟩
      hB0 hB1 hk hBk (show 3 ≤ S.card by omega) hSk hSB hshape
    apply DiskCovering.N20.Lower.Classification.AffineBudget.excludes_repeat_budget a S (ledger_price_nonneg i)
      (fun j _ => (ledger_bound i (a j) (ha0 j) (ha j)).le)
      (fun j => physical_le_arcUpper (ha j)) hsum hcapacity
    have hh := Rat.cast_lt (K := ℝ).mpr hstrict
    push_cast at hh
    simpa only [arcUpper] using hh

theorem short12_margin :
    (7-2 : ℝ)*(4817/10000)+2*(1903/5000)-4*(1-(12-7)*(873043/10^7)) < 1 := by
  norm_num

theorem short13_margin :
    (6-2 : ℝ)*(1361/5000)+2*(2333/10000)-(3/2)*(1-(13-6)*(873043/10^7)) < 1 := by
  norm_num

end DiskCovering.N20.Lower.Classification.SupportLineActual

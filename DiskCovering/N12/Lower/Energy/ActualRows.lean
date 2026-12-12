module

public import DiskCovering.N12.Lower.Energy.Catalog
public import DiskCovering.Exact.Interval.GapAngleBox
meta import DiskCovering.N12.Lower.Energy.Catalog
meta import DiskCovering.Exact.Interval.GapAngleBox

@[expose] public section
/-! Exact semantics of the original short-arc bit masks.  The physical
path and common-face-witness transport is provided once by `RealizedRows`,
for the same `Classification.Realization` consumed by all lower branches. -/

namespace DiskCovering.N12.Lower.Energy.Metric
open Root (angleCap)
open scoped BigOperators
open Exact.Interval.GapAngleBox

def EndOf (B i u : ℕ) : Prop := u = i ∨ u = (i+1)%B

def maskCoefficient (B i j k : ℕ) : ℚ := (GapRow.mk (gapMask B i j) 0).coeff k

/-- The complete finite mask identity; no bit-arithmetic fact is assumed
about the externally generated row. -/
private theorem masks_checked : ∀ B : Fin 12, 9 ≤ B.val →
    ∀ i j : Fin B.val, i < j →
      (∀ k : Fin B.val, 0 ≤ maskCoefficient B.val i.val j.val k.val) ∧
      (∑ k : Fin B.val, maskCoefficient B.val i.val j.val k.val) =
        ((min (j.val-i.val) (B.val-(j.val-i.val)) : ℕ) : ℚ) ∧
      (∀ k : Fin B.val, maskCoefficient B.val i.val j.val k.val =
        if 2*(j.val-i.val) < B.val then
          (if i.val ≤ k.val ∧ k.val < j.val then 1 else 0)
        else 1-(if i.val ≤ k.val ∧ k.val < j.val then 1 else 0)) := by
  native_decide

noncomputable def maskArc {B : ℕ} (i j : Fin B) (g : Fin B → ℝ) : ℝ :=
  ∑ k, (maskCoefficient B i.val j.val k.val : ℝ)*g k

theorem maskArc_formula {B : ℕ} (hB : 9 ≤ B ∧ B < 12)
    (i j : Fin B) (hij : i < j) (g : Fin B → ℝ)
    (hsum : ∑ k, g k = 2*Real.pi) :
    maskArc i j g = if 2*(j.val-i.val) < B then segmentSumR g i.val j.val
      else 2*Real.pi-segmentSumR g i.val j.val := by
  have h := (masks_checked ⟨B,hB.2⟩ hB.1 i j hij).2.2
  have hcoeff (k : Fin B) : (maskCoefficient B i.val j.val k.val : ℝ) =
      if 2*(j.val-i.val) < B then
        (if i.val ≤ k.val ∧ k.val < j.val then 1 else 0)
      else 1-(if i.val ≤ k.val ∧ k.val < j.val then 1 else 0) := by
    have hk := h k
    by_cases hs : 2*(j.val-i.val) < B <;>
      by_cases hc : i.val ≤ k.val ∧ k.val < j.val <;>
      simp only [hs,hc,ite_true,ite_false] at hk ⊢ <;>
      norm_num at hk ⊢ <;> exact_mod_cast hk
  have hsegment : (∑ k : Fin B,
      (if i.val ≤ k.val ∧ k.val < j.val then (1:ℝ) else 0)*g k) =
      segmentSumR g i.val j.val := by
    apply Finset.sum_congr rfl
    intro k _
    change (if i.val ≤ k.val ∧ k.val < j.val then (1 : ℝ) else 0)*g k =
      if i.val ≤ k.val ∧ k.val < j.val then g k else 0
    split_ifs <;> simp
  unfold maskArc
  simp_rw [hcoeff]
  by_cases hshort : 2*(j.val-i.val) < B
  · simpa only [ite_eq_left hshort] using hsegment
  · simp only [ite_eq_right hshort,sub_mul,one_mul,Finset.sum_sub_distrib,hsum,hsegment]

theorem maskArc_bounds {B : ℕ} (hB : 9 ≤ B ∧ B < 12)
    (i j : Fin B) (hij : i < j) (g : Fin B → ℝ)
    (hg : ∀ k, 0 ≤ g k ∧ g k ≤ (angleCap : ℝ)) :
    0 ≤ maskArc i j g ∧ maskArc i j g ≤
      ((min (j.val-i.val) (B-(j.val-i.val)) : ℕ) : ℝ)*(angleCap : ℝ) := by
  have h := masks_checked ⟨B,hB.2⟩ hB.1 i j hij
  have hn (k : Fin B) : (0 : ℝ) ≤ maskCoefficient B i.val j.val k.val := by
    exact_mod_cast h.1 k
  constructor
  · exact Finset.sum_nonneg (fun k _ => mul_nonneg (hn k) (hg k).1)
  · calc
      _ ≤ ∑ k, (maskCoefficient B i.val j.val k.val : ℝ)*(angleCap : ℝ) :=
        Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hg k).2 (hn k))
      _ = ((min (j.val-i.val) (B-(j.val-i.val)) : ℕ) : ℝ)*(angleCap : ℝ) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast h.2.1

end DiskCovering.N12.Lower.Energy.Metric

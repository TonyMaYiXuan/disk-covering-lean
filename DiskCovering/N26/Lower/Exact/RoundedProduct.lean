module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact error propagation for products of independently rounded integer
amplitudes and trigonometric table entries. -/

namespace DiskCovering.N26.Lower.Exact.RoundedProduct

private theorem table_abs_bound (T C : ℝ) (t : ℤ) (m : ℕ)
    (hT : 0 < T) (ht : |(t : ℝ) / T - C| ≤ 1 / T)
    (hm : |(t : ℝ)| ≤ (m : ℝ)) :
    |C| ≤ ((m : ℝ) + 1) / T := by
  have hTne : T ≠ 0 := ne_of_gt hT
  have hswap : |C - (t : ℝ) / T| = |(t : ℝ) / T - C| := by
    calc
      |C - (t : ℝ) / T| = |-(C - (t : ℝ) / T)| := by rw [abs_neg]
      _ = |(t : ℝ) / T - C| := by congr 1; ring
  have hdiv : |(t : ℝ) / T| = |(t : ℝ)| / T := by
    rw [abs_div, abs_of_pos hT]
  calc
    |C| = |(C - (t : ℝ) / T) + (t : ℝ) / T| := by congr 1; ring
    _ ≤ |C - (t : ℝ) / T| + |(t : ℝ) / T| := abs_add_le _ _
    _ = |(t : ℝ) / T - C| + |(t : ℝ)| / T := by rw [hswap, hdiv]
    _ ≤ 1 / T + (m : ℝ) / T := add_le_add ht (div_le_div_of_nonneg_right hm hT.le)
    _ = ((m : ℝ) + 1) / T := by ring

private theorem rounded_product_error (U T A C : ℝ) (u t : ℤ) (m : ℕ)
    (hU : 0 < U) (hT : 0 < T)
    (hu : |(u : ℝ) / U - A| ≤ 1 / U)
    (ht : |(t : ℝ) / T - C| ≤ 1 / T)
    (hm : |(t : ℝ)| ≤ (m : ℝ)) :
    |((u : ℝ) * (t : ℝ)) / (U * T) - A * C| ≤
      ((m : ℝ) + 1 + |(u : ℝ)|) / (U * T) := by
  have hC := table_abs_bound T C t m hT ht hm
  have hUne : U ≠ 0 := ne_of_gt hU
  have hTne : T ≠ 0 := ne_of_gt hT
  have hscale : ((u : ℝ) * (t : ℝ)) / (U * T) =
      ((u : ℝ) / U) * ((t : ℝ) / T) := by
    field_simp [hUne, hTne]
  have hdecomp : ((u : ℝ) / U) * ((t : ℝ) / T) - A * C =
      ((u : ℝ) / U) * ((t : ℝ) / T - C) + ((u : ℝ) / U - A) * C := by ring
  have herror : |((u : ℝ) / U) * ((t : ℝ) / T - C) +
        ((u : ℝ) / U - A) * C| ≤
      |(u : ℝ) / U| * (1 / T) + (1 / U) * |C| := by
    calc
      _ ≤ |(u : ℝ) / U| * |(t : ℝ) / T - C| +
          |(u : ℝ) / U - A| * |C| := by
        calc
          _ ≤ |(u : ℝ) / U * ((t : ℝ) / T - C)| +
              |((u : ℝ) / U - A) * C| := abs_add_le _ _
          _ = _ := by rw [abs_mul, abs_mul]
      _ ≤ |(u : ℝ) / U| * (1 / T) + (1 / U) * |C| := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
        · exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  have huabs : |(u : ℝ) / U| = |(u : ℝ)| / U := by
    rw [abs_div, abs_of_pos hU]
  calc
    _ = |((u : ℝ) / U) * ((t : ℝ) / T) - A * C| := by rw [hscale]
    _ = |((u : ℝ) / U) * ((t : ℝ) / T - C) +
        ((u : ℝ) / U - A) * C| := by rw [hdecomp]
    _ ≤ |(u : ℝ) / U| * (1 / T) + (1 / U) * |C| := herror
    _ = |(u : ℝ)| / U * (1 / T) + (1 / U) * |C| := by rw [huabs]
    _ ≤ |(u : ℝ)| / U * (1 / T) +
        (1 / U) * (((m : ℝ) + 1) / T) := by
      have hscaledC : (1 / U) * |C| ≤ (1 / U) * (((m : ℝ) + 1) / T) :=
        mul_le_mul_of_nonneg_left hC (by positivity)
      exact add_le_add (le_of_eq rfl) hscaledC
    _ = ((m : ℝ) + 1 + |(u : ℝ)|) / (U * T) := by
      field_simp [hUne, hTne]
      ring

theorem rounded_pair_error (U T A B C S : ℝ)
    (u v tc ts : ℤ) (mc ms : ℕ)
    (hU : 0 < U) (hT : 0 < T)
    (hu : |(u : ℝ)/U - A| ≤ 1/U)
    (hv : |(v : ℝ)/U - B| ≤ 1/U)
    (hc : |(tc : ℝ)/T - C| ≤ 1/T)
    (hs : |(ts : ℝ)/T - S| ≤ 1/T)
    (hmc : |(tc : ℝ)| ≤ (mc : ℝ))
    (hms : |(ts : ℝ)| ≤ (ms : ℝ)) :
    |((u : ℝ)*(tc : ℝ) + (v : ℝ)*(ts : ℝ))/(U*T) - (A*C+B*S)| ≤
      ((mc : ℝ)+(ms : ℝ)+2+|(u : ℝ)|+|(v : ℝ)|)/(U*T) := by
  have hu' := rounded_product_error U T A C u tc mc hU hT hu hc hmc
  have hv' := rounded_product_error U T B S v ts ms hU hT hv hs hms
  have hsum : ((u : ℝ) * (tc : ℝ) + (v : ℝ) * (ts : ℝ)) / (U * T) -
      (A * C + B * S) =
      (((u : ℝ) * (tc : ℝ)) / (U * T) - A * C) +
        (((v : ℝ) * (ts : ℝ)) / (U * T) - B * S) := by ring
  calc
    _ = |(((u : ℝ) * (tc : ℝ)) / (U * T) - A * C) +
        (((v : ℝ) * (ts : ℝ)) / (U * T) - B * S)| := by rw [hsum]
    _ ≤ |((u : ℝ) * (tc : ℝ)) / (U * T) - A * C| +
        |((v : ℝ) * (ts : ℝ)) / (U * T) - B * S| := abs_add_le _ _
    _ ≤ ((mc : ℝ) + 1 + |(u : ℝ)|) / (U * T) +
        ((ms : ℝ) + 1 + |(v : ℝ)|) / (U * T) := add_le_add hu' hv'
    _ = _ := by field_simp [ne_of_gt hU, ne_of_gt hT]; ring


end DiskCovering.N26.Lower.Exact.RoundedProduct

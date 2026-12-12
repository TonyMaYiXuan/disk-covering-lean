module

public import DiskCovering.N14.Lower.Energy.QuadraticSimplexAverage

@[expose] public section

namespace DiskCovering.N14.Lower.Residual.B10Simplex
open scoped BigOperators

-- A single fixed index map reads exactly the original 55 signed entries.
def pairIndex : Fin 10 → Fin 10 → Fin 55 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![1, 10, 11, 12, 13, 14, 15, 16, 17, 18],
    ![2, 11, 19, 20, 21, 22, 23, 24, 25, 26],
    ![3, 12, 20, 27, 28, 29, 30, 31, 32, 33],
    ![4, 13, 21, 28, 34, 35, 36, 37, 38, 39],
    ![5, 14, 22, 29, 35, 40, 41, 42, 43, 44],
    ![6, 15, 23, 30, 36, 41, 45, 46, 47, 48],
    ![7, 16, 24, 31, 37, 42, 46, 49, 50, 51],
    ![8, 17, 25, 32, 38, 43, 47, 50, 52, 53],
    ![9, 18, 26, 33, 39, 44, 48, 51, 53, 54]]

theorem pairIndex_symm : ∀ i j, pairIndex i j = pairIndex j i := by decide +kernel

structure Certificate where
  coefficient : Fin 55 → ℚ
  cubic : Bool

def margin : ℚ := 1/12500 + 1/10^15

def coefficient (c : Certificate) (i j : Fin 10) : ℚ :=
  c.coefficient (pairIndex i j)

def check (c : Certificate) : Bool :=
  if c.cubic then decide (∀ i j k : Fin 10, i ≤ j → j ≤ k →
    margin ≤ (coefficient c i j+coefficient c i k+coefficient c j k)/3)
  else decide (∀ i j : Fin 10, i ≤ j → margin ≤ coefficient c i j)

theorem coefficient_symm (c : Certificate) (i j : Fin 10) :
    coefficient c i j = coefficient c j i := by
  simp only [coefficient, pairIndex_symm i j]

/-- The checker consumes all 220 sorted triples for the signed case, or
all 55 pairs for the positive case. It proves the whole closed simplex. -/
theorem sound (c : Certificate) (hc : check c = true)
    (x : Fin 10 → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hx : ∑ i, x i = 1) :
    (margin : ℝ) ≤ DiskCovering.N14.Lower.Energy.QuadraticSimplexAverage.evaluate
      (fun i j => (coefficient c i j : ℝ)) x := by
  cases hb : c.cubic with
  | false =>
      simp only [check, hb, Bool.false_eq_true, ite_false] at hc
      have hchecked := of_decide_eq_true hc
      apply DiskCovering.N14.Lower.Energy.QuadraticSimplexAverage.lower _ x _ hx0 hx
      intro i j
      by_cases hij : i ≤ j
      · exact_mod_cast hchecked i j hij
      · rw [coefficient_symm c i j]
        exact_mod_cast hchecked j i (le_of_not_ge hij)
  | true =>
      simp only [check, hb, ite_true] at hc
      have hchecked := of_decide_eq_true hc
      apply DiskCovering.N14.Lower.Energy.QuadraticSimplexAverage.triple_lower _ x _ hx0 hx
      apply DiskCovering.N14.Lower.Energy.QuadraticSimplexAverage.all_triples_of_sorted
      · intro i j
        exact_mod_cast coefficient_symm c i j
      · intro i j k hij hjk
        exact_mod_cast hchecked i j k hij hjk

end DiskCovering.N14.Lower.Residual.B10Simplex

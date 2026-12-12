module

public import DiskCovering.Energy.Graph.GramDomination

@[expose] public section

/-! Exact quadratic certificates on a closed affine domain. The original
66 coefficients are stored once. A nonnegative sum of slack products proves
positivity on every boundary face as well as in the interior. -/
namespace DiskCovering.N14.Lower.Residual.B11Polynomial
open scoped BigOperators

def pairIndex : Fin 11 → Fin 11 → Fin 66 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],
    ![1, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20],
    ![2, 12, 21, 22, 23, 24, 25, 26, 27, 28, 29],
    ![3, 13, 22, 30, 31, 32, 33, 34, 35, 36, 37],
    ![4, 14, 23, 31, 38, 39, 40, 41, 42, 43, 44],
    ![5, 15, 24, 32, 39, 45, 46, 47, 48, 49, 50],
    ![6, 16, 25, 33, 40, 46, 51, 52, 53, 54, 55],
    ![7, 17, 26, 34, 41, 47, 52, 56, 57, 58, 59],
    ![8, 18, 27, 35, 42, 48, 53, 57, 60, 61, 62],
    ![9, 19, 28, 36, 43, 49, 54, 58, 61, 63, 64],
    ![10, 20, 29, 37, 44, 50, 55, 59, 62, 64, 65]]

theorem pairIndex_symm : ∀ i j, pairIndex i j = pairIndex j i := by decide +kernel

structure Certificate (s m : ℕ) where
  polynomial : Fin 66 → ℚ
  slack : Fin s → Fin 11 → ℚ
  left : Fin m → Fin s
  right : Fin m → Fin s
  multiplier : Fin m → ℚ

def matrixEntry {s m : ℕ} (c : Certificate s m) (i j : Fin 11) : ℚ :=
  if i = j then c.polynomial (pairIndex i j)
  else c.polynomial (pairIndex i j) / 2

def productEntry {s m : ℕ} (c : Certificate s m) (i j : Fin 11) : ℚ :=
  ∑ k, c.multiplier k *
    (c.slack (c.left k) i*c.slack (c.right k) j+
      c.slack (c.left k) j*c.slack (c.right k) i)/2

def check {s m : ℕ} (c : Certificate s m) : Bool := decide (
  (∀ k, 0 ≤ c.multiplier k) ∧
  (∀ i j : Fin 11, i ≤ j → matrixEntry c i j = productEntry c i j))

noncomputable def linear (a : Fin 11 → ℚ) (y : Fin 11 → ℝ) : ℝ :=
  ∑ i, (a i : ℝ)*y i

noncomputable def evaluate {s m : ℕ} (c : Certificate s m) (y : Fin 11 → ℝ) : ℝ :=
  ∑ i, ∑ j, y i*y j*(matrixEntry c i j : ℝ)

theorem matrixEntry_symm {s m : ℕ} (c : Certificate s m) (i j : Fin 11) :
    matrixEntry c i j = matrixEntry c j i := by
  by_cases hij : i=j
  · subst j
    rfl
  · simp [matrixEntry, hij, Ne.symm hij, pairIndex_symm i j]

theorem productEntry_symm {s m : ℕ} (c : Certificate s m) (i j : Fin 11) :
    productEntry c i j = productEntry c j i := by
  unfold productEntry
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem product_representation (a b : Fin 11 → ℚ) (y : Fin 11 → ℝ) :
    (∑ i, ∑ j, y i*y j*((a i : ℝ)*b j+(a j : ℝ)*b i)/2) =
      linear a y * linear b y := by
  have hprod (a b : Fin 11 → ℚ) :
      (∑ i, ∑ j, y i*y j*((a i : ℝ)*b j)) = linear a y*linear b y := by
    simp only [linear,Finset.sum_mul,Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have ht (i j : Fin 11) : y i*y j*((a i : ℝ)*b j+(a j : ℝ)*b i)/2 =
      (y i*y j*((a i : ℝ)*b j))/2+(y i*y j*((b i : ℝ)*a j))/2 := by ring
  simp_rw [ht,Finset.sum_add_distrib,← Finset.sum_div]
  rw [hprod,hprod]
  ring

theorem representation {s m : ℕ} (c : Certificate s m) (hc : check c = true)
    (y : Fin 11 → ℝ) :
    evaluate c y = ∑ k, (c.multiplier k : ℝ)*
      linear (c.slack (c.left k)) y * linear (c.slack (c.right k)) y := by
  have hh := (of_decide_eq_true hc).2
  have hentry (i j : Fin 11) : matrixEntry c i j = productEntry c i j := by
    by_cases hij : i ≤ j
    · exact hh i j hij
    · rw [matrixEntry_symm c i j, productEntry_symm c i j]
      exact hh j i (le_of_not_ge hij)
  let term (i j : Fin 11) (k : Fin m) : ℝ :=
      y i*y j*((c.multiplier k : ℝ)*
        ((c.slack (c.left k) i : ℝ)*c.slack (c.right k) j+
          (c.slack (c.left k) j : ℝ)*c.slack (c.right k) i)/2)
  have hexpand : evaluate c y = ∑ i, ∑ j, ∑ k, term i j k := by
    simp only [evaluate, hentry, productEntry, Rat.cast_sum, Rat.cast_div,
      Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat, Finset.mul_sum, term]
  have hswap : (∑ i, ∑ j, ∑ k, term i j k) =
      ∑ k, ∑ i, ∑ j, term i j k := by
    calc
      _ = ∑ i, ∑ k, ∑ j, term i j k := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hexpand, hswap]
  apply Finset.sum_congr rfl
  intro k _
  have ht (i j : Fin 11) : term i j k =
      (c.multiplier k : ℝ)*
        (y i*y j*((c.slack (c.left k) i : ℝ)*c.slack (c.right k) j+
          (c.slack (c.left k) j : ℝ)*c.slack (c.right k) i)/2) := by
    dsimp [term]
    ring
  simp_rw [ht, ← Finset.mul_sum]
  rw [product_representation]
  ring

/-- No positive slack is required: zero slack and the entire closed domain
are covered by nonnegativity of the explicit factors. -/
theorem sound {s m : ℕ} (c : Certificate s m) (hc : check c = true)
    (y : Fin 11 → ℝ) (hslack : ∀ i, 0 ≤ linear (c.slack i) y) :
    0 ≤ evaluate c y := by
  rw [representation c hc]
  apply Finset.sum_nonneg
  intro k _
  have hm : (0 : ℝ) ≤ c.multiplier k := by
    exact_mod_cast (of_decide_eq_true hc).1 k
  exact mul_nonneg (mul_nonneg hm (hslack (c.left k))) (hslack (c.right k))

/-- Restore the strictly positive constant removed before the original
nonnegative slack-product decomposition. -/
theorem restore_constant {s m : ℕ} (c : Certificate s m) (r : ℚ)
    (y : Fin 11 → ℝ) (hy : y 0=1) :
    Energy.Graph.GramDomination.quad (fun i j =>
      ((matrixEntry c i j+if i=0 ∧ j=0 then r else 0 : ℚ) : ℝ)) y =
      evaluate c y+(r : ℝ) := by
  have hbase : Energy.Graph.GramDomination.quad (fun i j => (matrixEntry c i j : ℝ)) y =
      evaluate c y := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hsplit : Energy.Graph.GramDomination.quad (fun i j =>
      ((matrixEntry c i j+if i=0 ∧ j=0 then r else 0 : ℚ) : ℝ)) y =
      Energy.Graph.GramDomination.quad (fun i j => (matrixEntry c i j : ℝ)) y+
        (r : ℝ)*y 0*y 0 := by
    have he (i j : Fin 11) :
        ((matrixEntry c i j + if i=0 ∧ j=0 then r else 0 : ℚ) : ℝ) * y i * y j =
          (matrixEntry c i j : ℝ)*y i*y j +
            if i=0 then (if j=0 then (r : ℝ)*y i*y j else 0) else 0 := by
      by_cases hi : i=0 <;> by_cases hj : j=0 <;>
        simp only [hi, hj, and_self, and_false, false_and, ite_true, ite_false,
          Rat.cast_add, add_mul, add_zero]
    simp only [Energy.Graph.GramDomination.quad, he, Finset.sum_add_distrib]
    simp
  rw [hsplit,hbase,hy]
  ring

end DiskCovering.N14.Lower.Residual.B11Polynomial

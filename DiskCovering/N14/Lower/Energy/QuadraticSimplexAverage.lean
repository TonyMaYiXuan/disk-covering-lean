module

public import DiskCovering.Energy.Simplex.CubicSimplex

@[expose] public section

/-! A signed quadratic form can be positive on a simplex even if some
coefficients are negative. Multiplication by `sum x = 1` gives a degree-three
average. The theorem uses no search or positivity of the original entries. -/

namespace DiskCovering.N14.Lower.Energy.QuadraticSimplexAverage
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I]

def evaluate (b : I → I → ℝ) (x : I → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * x j * b i j

theorem weight_sum (x : I → ℝ) (hx : ∑ i, x i = 1) :
    (∑ i, ∑ j, x i*x j) = 1 := by
  simp_rw [← Finset.mul_sum, hx, mul_one]
  exact hx

theorem lower (b : I → I → ℝ) (x : I → ℝ) (eta : ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hx : ∑ i, x i = 1)
    (hb : ∀ i j, eta ≤ b i j) : eta ≤ evaluate b x := by
  calc
    eta = (∑ i, ∑ j, x i*x j)*eta := by rw [weight_sum x hx, one_mul]
    _ = ∑ i, ∑ j, x i*x j*eta := by simp_rw [Finset.sum_mul]
    _ ≤ evaluate b x := Finset.sum_le_sum (fun i _ =>
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hb i j)
        (mul_nonneg (hx0 i) (hx0 j))))

theorem triple_representation (b : I → I → ℝ) (x : I → ℝ)
    (hx : ∑ i, x i = 1) :
    DiskCovering.Energy.Simplex.CubicSimplex.average x (fun i j k => (b i j+b i k+b j k)/3) = evaluate b x := by
  have hfirst : DiskCovering.Energy.Simplex.CubicSimplex.average x (fun i j _ => b i j) = evaluate b x := by
    unfold DiskCovering.Energy.Simplex.CubicSimplex.average evaluate
    have hterm (i j k : I) : x i*x j*x k*b i j = (x i*x j*b i j)*x k := by ring
    simp_rw [hterm, ← Finset.mul_sum, hx, mul_one]
  have hsecond : DiskCovering.Energy.Simplex.CubicSimplex.average x (fun i _ k => b i k) = evaluate b x := by
    unfold DiskCovering.Energy.Simplex.CubicSimplex.average evaluate
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    have hterm (j k : I) : x i*x j*x k*b i k = (x i*x k*b i k)*x j := by ring
    simp_rw [hterm, ← Finset.mul_sum, hx, mul_one]
  have hthird : DiskCovering.Energy.Simplex.CubicSimplex.average x (fun _ j k => b j k) = evaluate b x := by
    unfold DiskCovering.Energy.Simplex.CubicSimplex.average evaluate
    have hterm (i j k : I) : x i*x j*x k*b j k = x i*(x j*x k*b j k) := by ring
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, hx, one_mul]
  have hrepr : (fun i j k => (b i j+b i k+b j k)/3) =
      fun i j k => (1/3)*(b i j+b i k+b j k) := by
    funext i j k
    ring
  rw [hrepr, DiskCovering.Energy.Simplex.CubicSimplex.average_smul]
  simp_rw [DiskCovering.Energy.Simplex.CubicSimplex.average_add]
  rw [hfirst, hsecond, hthird]
  ring

theorem triple_lower (b : I → I → ℝ) (x : I → ℝ) (eta : ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hx : ∑ i, x i = 1)
    (hb : ∀ i j k, eta ≤ (b i j+b i k+b j k)/3) :
    eta ≤ evaluate b x := by
  have hmono := DiskCovering.Energy.Simplex.CubicSimplex.average_mono x hx0 (fun _ _ _ => eta)
    (fun i j k => (b i j+b i k+b j k)/3) hb
  have hconst : DiskCovering.Energy.Simplex.CubicSimplex.average x (fun _ _ _ => eta) = eta := by
    have h := DiskCovering.Energy.Simplex.CubicSimplex.average_separated x (fun _ => eta) (fun _ => 1) (fun _ => 1)
    simpa [← Finset.sum_mul, hx] using h
  rw [hconst, triple_representation b x hx] at hmono
  exact hmono

/-- Sorting is used only to transport a checked triple, not to enumerate
the ordered cube in the data representation. Repeated indices are retained. -/
theorem all_triples_of_sorted {I : Type*} [LinearOrder I]
    (b : I → I → ℝ) (hsymm : ∀ i j, b i j = b j i) (eta : ℝ)
    (h : ∀ i j k, i ≤ j → j ≤ k → eta ≤ (b i j+b i k+b j k)/3) :
    ∀ i j k, eta ≤ (b i j+b i k+b j k)/3 := by
  intro i j k
  by_cases hij : i ≤ j
  · by_cases hjk : j ≤ k
    · exact h i j k hij hjk
    · have hkj := lt_of_not_ge hjk
      by_cases hik : i ≤ k
      · have hh := h i k j hik hkj.le
        rw [hsymm k j] at hh
        linarith
      · have hki := lt_of_not_ge hik
        have hh := h k i j hki.le hij
        rw [hsymm k i, hsymm k j] at hh
        linarith
  · have hji := lt_of_not_ge hij
    by_cases hik : i ≤ k
    · have hh := h j i k hji.le hik
      rw [hsymm j i] at hh
      linarith
    · have hki := lt_of_not_ge hik
      by_cases hjk : j ≤ k
      · have hh := h j k i hjk hki.le
        rw [hsymm j i, hsymm k i] at hh
        linarith
      · have hkj := lt_of_not_ge hjk
        have hh := h k j i hkj.le hji.le
        rw [hsymm k j, hsymm k i, hsymm j i] at hh
        linarith

end
end DiskCovering.N14.Lower.Energy.QuadraticSimplexAverage

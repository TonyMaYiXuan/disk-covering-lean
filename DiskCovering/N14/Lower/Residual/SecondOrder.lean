module

public import DiskCovering.N14.Lower.Energy.CosineQuadraticLower
public import DiskCovering.Energy.Graph.GramDomination

@[expose] public section

namespace DiskCovering.N14.Residual.SecondOrder
open scoped BigOperators

def matrix {n m : ℕ} (frequency : Fin m → Fin n → ℤ) (lower : Fin m → ℚ)
    (i j : Fin n) : ℚ :=
  ∑ k, lower k*(frequency k i : ℚ)*(frequency k j : ℚ)

theorem quadratic_identity {n m : ℕ} (frequency : Fin m → Fin n → ℤ)
    (lower : Fin m → ℚ) (direction : Fin n → ℝ) :
    GramDomination.quad (fun i j => (matrix frequency lower i j : ℝ)) direction =
      ∑ k, (lower k : ℝ)*
        (CosinePolynomial.phase (fun i => (frequency k i : ℝ)) direction)^2 := by
  apply GramDomination.quad_gram_identity
    (fun i j => (matrix frequency lower i j : ℝ))
    (fun k i => (frequency k i : ℝ)) (fun k => (lower k : ℝ))
  intro i j
  simp only [matrix, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]

/-- A direct constant Hessian lower. Six branches set K=-H and hence need
no positivity certificate at all. The remaining branch proves this exact
quadratic inequality with the original single Gram. -/
theorem line_lower_of_quadratic {n m : ℕ}
    (frequency : Fin m → Fin n → ℤ) (coefficient lower : Fin m → ℚ)
    (K : Fin n → Fin n → ℚ)
    (hpositive : ∀ d : Fin n → ℝ, 0 ≤ GramDomination.quad
      (fun i j => ((matrix frequency lower i j+K i j : ℚ) : ℝ)) d)
    (theta direction : Fin n → ℝ)
    (hmodes : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k,
      (lower k : ℝ) ≤ -(coefficient k : ℝ)*Real.cos
        (CosinePolynomial.phase (fun j => (frequency k j : ℝ))
          (CosinePolynomial.line theta direction t))) :
    CosinePolynomial.evaluate (fun k j => (frequency k j : ℝ))
        (fun k => (coefficient k : ℝ)) theta +
      CosinePolynomial.first (fun k j => (frequency k j : ℝ))
        (fun k => (coefficient k : ℝ)) theta direction -
      GramDomination.quad (fun i j => (K i j : ℝ)) direction/2 ≤
    CosinePolynomial.evaluate (fun k j => (frequency k j : ℝ))
      (fun k => (coefficient k : ℝ))
      (CosinePolynomial.line theta direction 1) := by
  have hgramR := hpositive direction
  have hsplit : GramDomination.quad
      (fun i j => ((matrix frequency lower i j+K i j : ℚ) : ℝ)) direction =
      GramDomination.quad (fun i j => (matrix frequency lower i j : ℝ)) direction +
      GramDomination.quad (fun i j => (K i j : ℝ)) direction := by
    simp only [GramDomination.quad, Rat.cast_add, add_mul, Finset.sum_add_distrib]
  rw [hsplit, quadratic_identity] at hgramR
  have h := CosineQuadraticLower.line_lower
    (fun k j => (frequency k j : ℝ)) (fun k => (coefficient k : ℝ))
    theta direction (-GramDomination.quad (fun i j => (K i j : ℝ)) direction) (by
      intro t ht
      have hm : (∑ k, (lower k : ℝ)*
          (CosinePolynomial.phase (fun j => (frequency k j : ℝ)) direction)^2) ≤
        CosinePolynomial.second (fun k j => (frequency k j : ℝ))
          (fun k => (coefficient k : ℝ))
          (CosinePolynomial.line theta direction t) direction := by
        apply Finset.sum_le_sum
        intro k _
        exact mul_le_mul_of_nonneg_right (hmodes t ht k) (sq_nonneg _)
      linarith)
  linarith

/-- The sole residual Gram is used only for `H+K`. K is allowed to be
indefinite; its sign never appears as an assumption. -/
theorem line_lower_of_gram {n m rank : ℕ}
    (frequency : Fin m → Fin n → ℤ) (coefficient lower : Fin m → ℚ)
    (K : Fin n → Fin n → ℚ) (gram : GramDomination.Certificate n rank)
    (hgram : GramDomination.check
      (fun i j => matrix frequency lower i j+K i j) gram = true)
    (theta direction : Fin n → ℝ)
    (hmodes : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k,
      (lower k : ℝ) ≤ -(coefficient k : ℝ)*Real.cos
        (CosinePolynomial.phase (fun j => (frequency k j : ℝ))
          (CosinePolynomial.line theta direction t))) :
    CosinePolynomial.evaluate (fun k j => (frequency k j : ℝ))
        (fun k => (coefficient k : ℝ)) theta +
      CosinePolynomial.first (fun k j => (frequency k j : ℝ))
        (fun k => (coefficient k : ℝ)) theta direction -
      GramDomination.quad (fun i j => (K i j : ℝ)) direction/2 ≤
    CosinePolynomial.evaluate (fun k j => (frequency k j : ℝ))
      (fun k => (coefficient k : ℝ))
      (CosinePolynomial.line theta direction 1) :=
  line_lower_of_quadratic frequency coefficient lower K
    (GramDomination.check_sound _ gram hgram) theta direction hmodes

end DiskCovering.N14.Residual.SecondOrder

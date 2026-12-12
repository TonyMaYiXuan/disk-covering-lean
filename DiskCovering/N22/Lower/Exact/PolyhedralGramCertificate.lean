module

public import DiskCovering.Energy.Graph.GramDomination

@[expose] public section

/-!
Exact Gram plus nonnegative-facet-product certificates on a simplex.

The input matrix and the facet matrix are arguments of the checker: a certificate
cannot silently substitute its own geometric quadratic form.  All stored data
are rational.  Symmetry of the multiplier matrix is unnecessary for soundness.
The continuous conclusion includes boundary points and zero coordinates.

This source was written without running Lean in the authoring environment.
-/

namespace DiskCovering.N22.Lower.Exact.PolyhedralGramCertificate

open scoped BigOperators

def gram {n rank : ℕ} (L : Fin n → Fin rank → ℚ) (i j : Fin n) : ℚ :=
  ∑ k, L i k * L j k

def facetProduct {n facets : ℕ} (V : Fin facets → Fin n → ℚ)
    (N : Fin facets → Fin facets → ℚ) (i j : Fin n) : ℚ :=
  ∑ p, ∑ q, V p i * N p q * V q j

structure Certificate (n facets rank : ℕ) where
  factor : Fin n → Fin rank → ℚ
  multiplier : Fin facets → Fin facets → ℚ
  margin : ℚ

def check {n facets rank : ℕ} (Q : Fin n → Fin n → ℚ)
    (V : Fin facets → Fin n → ℚ) (c : Certificate n facets rank) : Bool :=
  decide (0 < c.margin) &&
  decide (∀ p q, 0 ≤ c.multiplier p q) &&
  decide (∀ i j, c.margin ≤ Q i j - gram c.factor i j -
    facetProduct V c.multiplier i j)

private theorem sum_four_swap
    {I J P Q : Type*} [Fintype I] [Fintype J] [Fintype P] [Fintype Q]
    (f : I → J → P → Q → ℝ) :
    (∑ i, ∑ j, ∑ p, ∑ q, f i j p q) =
      ∑ p, ∑ q, ∑ i, ∑ j, f i j p q := by
  calc
    _ = ∑ i, ∑ p, ∑ j, ∑ q, f i j p q := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_comm
    _ = ∑ p, ∑ i, ∑ j, ∑ q, f i j p q := Finset.sum_comm
    _ = ∑ p, ∑ i, ∑ q, ∑ j, f i j p q := by
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      exact Finset.sum_comm

theorem gram_nonneg {n rank : ℕ} (L : Fin n → Fin rank → ℚ)
    (x : Fin n → ℝ) :
    0 ≤ Energy.Graph.GramDomination.quad (fun i j => (gram L i j : ℝ)) x := by
  apply Energy.Graph.GramDomination.quad_nonneg_of_gram
    (fun i j => (gram L i j : ℝ))
    (fun k i => (L i k : ℝ)) (fun _ => 1)
  · intro i j
    simp [gram]
  · intro k
    norm_num

theorem facetProduct_identity {n facets : ℕ}
    (V : Fin facets → Fin n → ℚ) (N : Fin facets → Fin facets → ℚ)
    (x : Fin n → ℝ) :
    Energy.Graph.GramDomination.quad (fun i j => (facetProduct V N i j : ℝ)) x =
      ∑ p, ∑ q, (N p q : ℝ) *
        (∑ i, (V p i : ℝ) * x i) * (∑ j, (V q j : ℝ) * x j) := by
  unfold Energy.Graph.GramDomination.quad facetProduct
  simp only [Rat.cast_sum, Rat.cast_mul, Finset.sum_mul]
  rw [sum_four_swap]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.mul_sum Finset.univ (fun i => (V p i : ℝ) * x i) (N p q : ℝ), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem facetProduct_nonneg {n facets : ℕ}
    (V : Fin facets → Fin n → ℚ) (N : Fin facets → Fin facets → ℚ)
    (hN : ∀ p q, 0 ≤ N p q) (x : Fin n → ℝ)
    (hx : ∀ p, 0 ≤ ∑ i, (V p i : ℝ) * x i) :
    0 ≤ Energy.Graph.GramDomination.quad (fun i j => (facetProduct V N i j : ℝ)) x := by
  rw [facetProduct_identity]
  apply Finset.sum_nonneg
  intro p hp
  apply Finset.sum_nonneg
  intro q hq
  have hNreal : (0 : ℝ) ≤ (N p q : ℝ) := by exact_mod_cast hN p q
  exact mul_nonneg (mul_nonneg hNreal (hx p)) (hx q)

private theorem quad_constant {n : ℕ} (x : Fin n → ℝ) (e : ℝ) :
    Energy.Graph.GramDomination.quad (fun _ _ => e) x = e * (∑ i, x i)^2 := by
  unfold Energy.Graph.GramDomination.quad
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- A positive checked entrywise remainder gives a uniform lower bound,
including all faces of the closed simplex.  The facet values refer to the
same vector `x`; no geometric resource is duplicated. -/
theorem check_sound {n facets rank : ℕ} (Q : Fin n → Fin n → ℚ)
    (V : Fin facets → Fin n → ℚ) (c : Certificate n facets rank)
    (hcheck : check Q V c = true) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    (hfacets : ∀ p, 0 ≤ ∑ i, (V p i : ℝ) * x i) :
    (c.margin : ℝ) ≤ Energy.Graph.GramDomination.quad (fun i j => (Q i j : ℝ)) x := by
  have hc : (0 < c.margin ∧ ∀ p q, 0 ≤ c.multiplier p q) ∧
      (∀ i j, c.margin ≤ Q i j - gram c.factor i j -
        facetProduct V c.multiplier i j) := by
    simpa only [check, Bool.and_eq_true, decide_eq_true_eq] using hcheck
  have hentry :
      Energy.Graph.GramDomination.quad (fun _ _ => (c.margin : ℝ)) x ≤
        Energy.Graph.GramDomination.quad
          (fun i j => (Q i j : ℝ) - (gram c.factor i j : ℝ) -
            (facetProduct V c.multiplier i j : ℝ)) x := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    have hm : (c.margin : ℝ) ≤ (Q i j : ℝ) -
        (gram c.factor i j : ℝ) - (facetProduct V c.multiplier i j : ℝ) := by
      exact_mod_cast hc.2 i j
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hm (hx i)) (hx j)
  rw [quad_constant, hsum] at hentry
  simp only [one_pow, mul_one] at hentry
  rw [Energy.Graph.GramDomination.quad_sub, Energy.Graph.GramDomination.quad_sub] at hentry
  have hg := gram_nonneg c.factor x
  have hf := facetProduct_nonneg V c.multiplier hc.1.2 x hfacets
  linarith

theorem check_sound_pos {n facets rank : ℕ} (Q : Fin n → Fin n → ℚ)
    (V : Fin facets → Fin n → ℚ) (c : Certificate n facets rank)
    (hcheck : check Q V c = true) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    (hfacets : ∀ p, 0 ≤ ∑ i, (V p i : ℝ) * x i) :
    0 < Energy.Graph.GramDomination.quad (fun i j => (Q i j : ℝ)) x := by
  have hm : 0 < c.margin := by
    have hc := hcheck
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.1.1
  have hmreal : (0 : ℝ) < (c.margin : ℝ) := by exact_mod_cast hm
  exact hmreal.trans_le (check_sound Q V c hcheck x hx hsum hfacets)

/-- The last energy contradiction is independent of how a matrix was proposed.
`hminorant` must be proved for the actual graph energy and the actual angles. -/
theorem excludes_energy {n facets rank : ℕ} (Q : Fin n → Fin n → ℚ)
    (V : Fin facets → Fin n → ℚ) (c : Certificate n facets rank)
    (hcheck : check Q V c = true) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    (hfacets : ∀ p, 0 ≤ ∑ i, (V p i : ℝ) * x i)
    {energy target : ℝ}
    (hminorant : Energy.Graph.GramDomination.quad (fun i j => (Q i j : ℝ)) x ≤
      energy - target) (hupper : energy ≤ target) : False := by
  have hpos := check_sound_pos Q V c hcheck x hx hsum hfacets
  linarith

end DiskCovering.N22.Lower.Exact.PolyhedralGramCertificate

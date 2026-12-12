module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Tactic

@[expose] public section

/-!
One semantic layer for both the ordinary quadratic certificates and the
wheel quartic certificate.  The supplied factors are arbitrary polynomials;
there is no Cholesky, LDL, optimizer, or branch-tree algorithm to formalize.
-/

namespace DiskCovering.N11.Lower.Energy.CappedPolynomial

open scoped BigOperators
open MvPolynomial

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℚ

noncomputable def variableSum (n : ℕ) : Poly n := ∑ i, X i

noncomputable def eval {n : ℕ} (x : Fin n → ℝ) : Poly n →+* ℝ :=
  MvPolynomial.eval₂Hom (Rat.castHom ℝ) x

theorem eval_variableSum {n : ℕ} (x : Fin n → ℝ) :
    eval x (variableSum n) = ∑ i, x i := by
  simp [eval, variableSum]

theorem eval_nonneg_of_coeff {n : ℕ} (p : Poly n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hp : ∀ d, 0 ≤ p.coeff d) :
    0 ≤ eval x p := by
  change 0 ≤ p.eval₂ (Rat.castHom ℝ) x
  rw [MvPolynomial.eval₂_eq']
  apply Finset.sum_nonneg
  intro d hd
  apply mul_nonneg
  · exact Rat.cast_nonneg.mpr (hp d)
  · exact Finset.prod_nonneg (fun i _ => pow_nonneg (hx i) _)

def checkCoefficients {n : ℕ} (p : Poly n) : Bool :=
  Finset.fold Bool.and true (fun d => decide (0 ≤ p.coeff d)) p.support

theorem checkCoefficients_sound {n : ℕ} (p : Poly n)
    (h : checkCoefficients p = true) : ∀ d, 0 ≤ p.coeff d := by
  classical
  have hall (s : Finset (Fin n →₀ ℕ)) :
      Finset.fold Bool.and true (fun e => decide (0 ≤ p.coeff e)) s = true →
        ∀ e ∈ s, 0 ≤ p.coeff e := by
    induction s using Finset.induction_on with
    | empty => intro hs; simp
    | @insert a s ha ih =>
        intro hs
        rw [Finset.fold_insert (op := Bool.and) (b := true)
          (f := fun e => decide (0 ≤ p.coeff e)) ha] at hs
        simp only [Bool.and_eq_true] at hs
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he
        · exact of_decide_eq_true hs.1
        · exact ih hs.2 e he
  intro d
  by_cases hd : d ∈ p.support
  · exact hall p.support h d hd
  · have hz : p.coeff d = 0 := by
      by_contra hne
      exact hd (MvPolynomial.mem_support_iff.mpr hne)
    simp [hz]

/-- A cap generator may use different indices.  Ordinary certificates use
all x_i*(a*S-x_j); the wheel uses the ten diagonal choices i=j. -/
noncomputable def localizer {n : ℕ} (a : ℚ) : Option (Fin n × Fin n) → Poly n
  | none => 1
  | some (i,j) => X i * (C a * variableSum n - X j)

structure Term (n : ℕ) where
  weight : ℚ
  factor : Poly n
  cap : Option (Fin n × Fin n)

noncomputable def nonnegativePart {n m : ℕ} (a : ℚ) (terms : Fin m → Term n) : Poly n :=
  ∑ k, C (terms k).weight * (terms k).factor^2 * localizer a (terms k).cap

theorem localizer_nonneg {n : ℕ} (a : ℚ) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    (hcap : ∀ i, x i ≤ (a : ℝ)) (choice : Option (Fin n × Fin n)) :
    0 ≤ eval x (localizer a choice) := by
  cases choice with
  | none => simp [localizer, eval]
  | some ij =>
      rcases ij with ⟨i,j⟩
      have he : eval x (localizer a (some (i,j))) = x i*((a : ℝ)-x j) := by
        simp [localizer, eval, variableSum, hsum]
      rw [he]
      exact mul_nonneg (hx i) (sub_nonneg.mpr (hcap j))

theorem nonnegativePart_nonneg {n m : ℕ} (a : ℚ)
    (terms : Fin m → Term n) (hw : ∀ k, 0 ≤ (terms k).weight)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 1) (hcap : ∀ i, x i ≤ (a : ℝ)) :
    0 ≤ eval x (nonnegativePart a terms) := by
  rw [nonnegativePart, map_sum]
  apply Finset.sum_nonneg
  intro k hk
  rw [map_mul, map_mul, map_pow]
  have hw' : 0 ≤ eval x (C (terms k).weight) := by
    simpa [eval] using (Rat.cast_nonneg.mpr (hw k) : 0 ≤ ((terms k).weight : ℝ))
  exact mul_nonneg (mul_nonneg hw' (sq_nonneg _))
    (localizer_nonneg a x hx hsum hcap (terms k).cap)

/-- The degree is 2 for every ordinary residual, and 4 for the wheel.  It is
only the homogenizing power of S; no generic Bernstein index library is used. -/
noncomputable def check {n m : ℕ} (a τ : ℚ) (degree : ℕ) (lower : Poly n)
    (terms : Fin m → Term n) : Bool :=
  decide (∀ k, 0 ≤ (terms k).weight) &&
  checkCoefficients
    (lower - nonnegativePart a terms - C τ * variableSum n ^ degree)

theorem check_sound {n m : ℕ} (a τ : ℚ) (degree : ℕ)
    (lower : Poly n) (terms : Fin m → Term n)
    (hcheck : check a τ degree lower terms = true)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 1) (hcap : ∀ i, x i ≤ (a : ℝ)) :
    (τ : ℝ) ≤ eval x lower := by
  have hc : (∀ k, 0 ≤ (terms k).weight) ∧
      checkCoefficients
        (lower - nonnegativePart a terms - C τ * variableSum n ^ degree) = true := by
    simpa only [check, Bool.and_eq_true, decide_eq_true_eq] using hcheck
  have hn := nonnegativePart_nonneg a terms hc.1 x hx hsum hcap
  have hr := eval_nonneg_of_coeff
    (lower - nonnegativePart a terms - C τ * variableSum n ^ degree) x hx
    (checkCoefficients_sound _ hc.2)
  have hS : eval x (variableSum n) = 1 := by
    rw [eval_variableSum, hsum]
  simp only [map_sub, map_mul, map_pow, hS, one_pow, mul_one] at hr
  have hτ : eval x (C τ) = (τ : ℝ) := by simp [eval]
  rw [hτ] at hr
  linarith


end DiskCovering.N11.Lower.Energy.CappedPolynomial

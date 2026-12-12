module

public import DiskCovering.Energy.Analytic.QuadraticSimplex
public import DiskCovering.Energy.Graph.GramDomination

@[expose] public section

/-!
Single-sided quadratic Hessian and affine scalar envelopes.

No interval LDL algorithm, inverse or triangle predicate occurs.

A case adapter binds these estimates to its raw Fourier function and
finite table to obtain bounds on the proposal domain.
-/

namespace DiskCovering.Energy.Analytic.QuadraticCosine

open scoped BigOperators
open DiskCovering.Energy.Analytic.QuadraticSimplex
noncomputable section

variable {I M D : Type*} [Fintype I] [Fintype M] [Fintype D]

theorem average_sum (x : I → ℝ) (f : M → I → I → ℝ) :
    average x (fun i j => ∑ m, f m i j) = ∑ m, average x (f m) := by
  unfold average
  simp only [Finset.mul_sum]
  calc
    (∑ i, ∑ j, ∑ m, x i*x j*f m i j) =
        ∑ i, ∑ m, ∑ j, x i*x j*f m i j := by
          apply Finset.sum_congr rfl
          intro i hi
          exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Matrix inequality written as the common rank-one quadratic form. The
finite hypotheses are one scalar bound per mode/pair and one matrix bound
per pair. A whole-domain cosine representation is not assumed. -/
theorem quadratic_lower
    (freq : M → D → ℝ) (a center R : M → ℝ) (vertex : M → I → ℝ)
    (lower : M → I → I → ℝ) (γ : ℝ) (x : I → ℝ) (h : D → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    (hvertex : ∀ m i, |vertex m i| ≤ R m)
    (hmode : ∀ m i j, lower m i j ≤
      cosinePolar (vertex m) (a m) (center m) (R m) i j -
        |a m| * DiskCovering.Energy.Analytic.TrigonometricQuadratic.error (center m) (R m))
    (hcoeff : ∀ i j, γ*(∑ d, h d^2) ≤
      ∑ m, lower m i j*(∑ d, freq m d*h d)^2) :
    γ*(∑ d, h d^2) ≤
      ∑ m, a m*Real.cos (center m+∑ i, x i*vertex m i)*
        (∑ d, freq m d*h d)^2 := by
  let power : M → ℝ := fun m => (∑ d, freq m d*h d)^2
  have havg := average_mono x hx (fun _ _ => γ*(∑ d, h d^2))
    (fun i j => ∑ m, lower m i j*power m) hcoeff
  rw [average_const x hsum, average_sum] at havg
  have hid (m : M) : average x (fun i j => lower m i j*power m) =
      average x (lower m)*power m := by
    have ht : (fun i j => lower m i j*power m) =
        fun i j => power m*lower m i j := by funext i j; ring
    rw [ht, average_smul]
    ring
  simp_rw [hid] at havg
  have hm (m : M) : average x (lower m)*power m ≤
      a m*Real.cos (center m+∑ i, x i*vertex m i)*power m := by
    exact mul_le_mul_of_nonneg_right
      (cosine_lower x (vertex m) hx hsum (a m) (center m) (R m) (lower m)
        (hvertex m) (hmode m)) (sq_nonneg _)
  exact havg.trans (Finset.sum_le_sum (fun m _ => hm m))

/-- The degree-one companion. Only a finite scalar coefficient sum at each
vertex is checked; the entire continuous angle domain follows here. -/
theorem affine_scalar_upper
    (a center R : M → ℝ) (vertex : M → I → ℝ) (U : ℝ) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    (hvertex : ∀ m i, |vertex m i| ≤ R m)
    (hcoeff : ∀ i, (∑ m, (a m*Real.cos (center m) -
      a m*Real.sin (center m)*vertex m i + |a m| * (R m)^2/2)) ≤ U) :
    (∑ m, a m*Real.cos (center m+∑ i, x i*vertex m i)) ≤ U := by
  let coeff : M → I → ℝ := fun m i =>
    a m*Real.cos (center m) - a m*Real.sin (center m)*vertex m i +
      |a m| * (R m)^2/2
  have hid (m : M) : (∑ i, x i*coeff m i) =
      a m*DiskCovering.Energy.Analytic.TrigonometricQuadratic.affine (center m) (∑ i, x i*vertex m i) +
        |a m| * (R m)^2/2 := by
    have ht (i : I) : x i*coeff m i =
        (a m*Real.cos (center m) + |a m| * (R m)^2/2)*x i -
        (a m*Real.sin (center m))*(x i*vertex m i) := by
      dsimp [coeff]
      ring
    simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    unfold DiskCovering.Energy.Analytic.TrigonometricQuadratic.affine
    ring
  have hm (m : M) : a m*Real.cos (center m+∑ i, x i*vertex m i) ≤
      ∑ i, x i*coeff m i := by
    have he := (abs_le.mp (DiskCovering.Energy.Analytic.TrigonometricQuadratic.weighted_affine_error
      (a m) (center m) (R m) (∑ i, x i*vertex m i)
      (phase_abs_le x (vertex m) hx hsum (R m) (hvertex m)))).2
    rw [hid]
    linarith
  have hsumle := Finset.sum_le_sum (fun m (_ : m ∈ (Finset.univ : Finset M)) => hm m)
  have hcoeff' (i : I) : ∑ m, coeff m i ≤ U := by
    simpa only [coeff] using hcoeff i
  have hupper : (∑ m, ∑ i, x i*coeff m i) ≤ U := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ i, x i*(∑ m, coeff m i) := by simp only [Finset.mul_sum]
      _ ≤ ∑ i, x i*U := Finset.sum_le_sum
        (fun i _ => mul_le_mul_of_nonneg_left (hcoeff' i) (hx i))
      _ = U := by rw [← Finset.sum_mul, hsum, one_mul]
  exact hsumle.trans hupper

def coefficientMatrix (freq : M → D → ℚ) (lower : M → I → I → ℚ)
    (i j : I) (u v : D) : ℚ :=
  ∑ m, lower m i j*freq m u*freq m v

omit [Fintype I] in
theorem coefficientMatrix_quadratic
    (freq : M → D → ℚ) (lower : M → I → I → ℚ) (i j : I) (h : D → ℝ) :
    Graph.GramDomination.quad (fun u v => (coefficientMatrix freq lower i j u v : ℝ)) h =
      ∑ m, (lower m i j : ℝ)*(∑ d, (freq m d : ℝ)*h d)^2 := by
  apply Graph.GramDomination.quad_gram_identity
  intro u v
  simp [coefficientMatrix, Rat.cast_sum, Rat.cast_mul]

/-- Given rational Gram coefficients certify a diagonal curvature margin.
No algorithm, inverse, strict pivot or nonsingularity is required. -/
theorem rational_gram_lower {n rank : ℕ}
    (A : Fin n → Fin n → ℚ) (γ : ℚ) (cert : Graph.GramDomination.Certificate n rank)
    (hcheck : Graph.GramDomination.check
      (fun i j => A i j - if i = j then γ else 0) cert = true)
    (h : Fin n → ℝ) :
    (γ : ℝ)*(∑ i, h i^2) ≤ Graph.GramDomination.quad (fun i j => (A i j : ℝ)) h := by
  have hn := Graph.GramDomination.check_sound
    (fun i j => A i j - if i = j then γ else 0) cert hcheck h
  have hcast : (fun i j => ((A i j - if i = j then γ else 0 : ℚ) : ℝ)) =
      fun i j => (A i j : ℝ) - if i = j then (γ : ℝ) else 0 := by
    funext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hcast, Graph.GramDomination.quad_sub] at hn
  have hdiag : Graph.GramDomination.quad
      (fun i j : Fin n => if i = j then (γ : ℝ) else 0) h =
      (γ : ℝ)*(∑ i, h i^2) := by
    have hrow (i : Fin n) :
        (∑ j, (if i = j then (γ : ℝ) else 0)*h i*h j) = (γ : ℝ)*h i^2 := by
      simp [pow_two]; ring
    unfold Graph.GramDomination.quad
    calc
      _ = ∑ i, (γ : ℝ)*h i^2 := by
        apply Finset.sum_congr rfl
        intro i _
        exact hrow i
      _ = (γ : ℝ)*(∑ i, h i^2) := by rw [← Finset.mul_sum]
  rw [hdiag] at hn
  linarith

end
end DiskCovering.Energy.Analytic.QuadraticCosine

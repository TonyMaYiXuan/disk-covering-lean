module

public import DiskCovering.Energy.Analytic.CubicEnvelope
public import DiskCovering.Energy.Simplex.SimplexBernstein

@[expose] public section

/-! A finite cubic coefficient table certifies a whole-simplex cosine
matrix. The coefficient matrices are defined from the same scalar table;
their representation is proved here, rather than assumed by the caller.
Taylor remainders are already subtracted in the finite matrices, while
coefficient rounding spends an explicit operator-norm margin. -/

namespace DiskCovering.Energy.Analytic.BernsteinCosine
open Exact.Matrix (rational_ldl_posDef)
open scoped BigOperators
open DiskCovering.Energy.Analytic.CubicSimplex Simplex.CubicSimplex Simplex.SimplexBernstein
noncomputable section

variable {I M D : Type*} [Fintype I] [Fintype M] [Fintype D]

def rankOne (v : D → ℝ) : Matrix D D ℝ := fun i j => v i * v j

theorem quadraticForm_rankOne (v h : D → ℝ) :
    quadraticForm (rankOne v) h = (∑ i, v i * h i)^2 := by
  simp only [quadraticForm, rankOne, dotProduct, Matrix.mulVec, pow_two,
    Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem quadraticForm_sum_smul (q : M → ℝ) (v : M → D → ℝ) (h : D → ℝ) :
    quadraticForm (∑ m, q m • rankOne (v m)) h =
      ∑ m, q m * (∑ i, v m i * h i)^2 := by
  simp only [quadraticForm, Matrix.sum_mulVec, Matrix.smul_mulVec,
    dotProduct_sum, dotProduct_smul, smul_eq_mul]
  change (∑ m, q m * quadraticForm (rankOne (v m)) h) = _
  simp only [quadraticForm_rankOne]

def coefficientMatrix (freq : M → D → ℚ)
    (rounded : M → I → I → I → ℚ) (remainder : M → ℚ)
    (i j k : I) : Matrix D D ℚ :=
  fun p q => ∑ m, (rounded m i j k - remainder m) * freq m p * freq m q

def cosineMatrix (freq : M → D → ℚ) (a center : M → ℝ)
    (vertex : M → I → ℝ) (x : I → ℝ) : Matrix D D ℝ :=
  ∑ m, (a m * Real.cos (center m + ∑ i, x i * vertex m i)) •
    rankOne (fun d => (freq m d : ℝ))

omit [Fintype I] in
theorem coefficientMatrix_quadratic (freq : M → D → ℚ)
    (rounded : M → I → I → I → ℚ) (remainder : M → ℚ)
    (i j k : I) (h : D → ℝ) :
    quadraticForm ((coefficientMatrix freq rounded remainder i j k).map
      ((↑) : ℚ → ℝ)) h =
      ∑ m, ((rounded m i j k : ℝ) - (remainder m : ℝ)) *
        (∑ d, (freq m d : ℝ) * h d)^2 := by
  have hm : (coefficientMatrix freq rounded remainder i j k).map ((↑) : ℚ → ℝ) =
      ∑ m, ((rounded m i j k : ℝ) - (remainder m : ℝ)) •
        rankOne (fun d => (freq m d : ℝ)) := by
    ext p q
    simp [coefficientMatrix, rankOne, Matrix.sum_apply, Matrix.smul_apply]
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [hm, quadraticForm_sum_smul]

theorem average_sum (x : I → ℝ) (f : M → I → I → I → ℝ) :
    average x (fun i j k => ∑ m, f m i j k) = ∑ m, average x (f m) := by
  unfold average
  simp only [Finset.mul_sum]
  calc
    (∑ i, ∑ j, ∑ k, ∑ m, x i * x j * x k * f m i j k) =
        ∑ i, ∑ j, ∑ m, ∑ k, x i * x j * x k * f m i j k := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = ∑ i, ∑ m, ∑ j, ∑ k, x i * x j * x k * f m i j k := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Only finitely many vertex and coefficient bounds occur in the
hypotheses. No whole-domain Hessian or representation premise is used. -/
theorem quadratic_lower
    (freq : M → D → ℚ) (a center R δ : M → ℝ)
    (vertex : M → I → ℝ)
    (rounded : M → I → I → I → ℚ) (remainder : M → ℚ)
    (γ : ℝ) (x : I → ℝ) (h : D → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    (hδ : ∀ m, 0 ≤ δ m)
    (hvertex : ∀ m i, |vertex m i| ≤ R m)
    (hround : ∀ m i j k, |(rounded m i j k : ℝ) -
      polar (vertex m) (a m * Real.cos (center m)) (-a m * Real.sin (center m))
        (-a m * Real.cos (center m)/2) (a m * Real.sin (center m)/6) i j k| ≤ δ m)
    (hremainder : ∀ m, |a m| * (R m)^4/24 ≤ (remainder m : ℝ))
    (hcoeff : ∀ i j k,
      γ * ∑ d, h d^2 ≤ quadraticForm
        ((coefficientMatrix freq rounded remainder i j k).map ((↑) : ℚ → ℝ)) h) :
    (γ - ∑ m, δ m * ∑ d, (freq m d : ℝ)^2) * ∑ d, h d^2 ≤
      quadraticForm (cosineMatrix freq a center vertex x) h := by
  let power : M → ℝ := fun m => (∑ d, (freq m d : ℝ) * h d)^2
  let coeff : I → I → I → ℝ := fun i j k =>
    ∑ m, ((rounded m i j k : ℝ) - (remainder m : ℝ)) * power m
  have hcoeff' : ∀ i j k, γ * ∑ d, h d^2 ≤ coeff i j k := by
    intro i j k
    simpa only [coefficientMatrix_quadratic, coeff, power] using hcoeff i j k
  have havg : γ * ∑ d, h d^2 ≤ average x coeff := by
    have hm := average_mono x hx (fun _ _ _ => γ * ∑ d, h d^2) coeff hcoeff'
    rwa [average_const x hsum] at hm
  have hmode (m : M) :
      (average x (fun i j k => (rounded m i j k : ℝ)) - (remainder m : ℝ) - δ m) * power m ≤
        a m * Real.cos (center m + ∑ i, x i * vertex m i) * power m := by
    have he := (abs_le.mp (cosine_envelope_error x (vertex m) hx hsum
      (a m) (center m) (R m) (δ m) (hvertex m)
      (fun i j k => (rounded m i j k : ℝ)) (hround m))).1
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith [hremainder m]
  have havgid : average x coeff =
      ∑ m, (average x (fun i j k => (rounded m i j k : ℝ)) - (remainder m : ℝ)) * power m := by
    unfold coeff
    rw [average_sum]
    apply Finset.sum_congr rfl
    intro m _
    have ht : (fun i j k => ((rounded m i j k : ℝ) - (remainder m : ℝ)) * power m) =
        fun i j k => power m * (rounded m i j k : ℝ) + -(power m * (remainder m : ℝ)) := by
      funext i j k
      ring
    rw [ht, average_add, average_smul, average_const x hsum]
    ring
  have hlower : γ * ∑ d, h d^2 - ∑ m, δ m * power m ≤
      ∑ m, a m * Real.cos (center m + ∑ i, x i * vertex m i) * power m := by
    have hm := Finset.sum_le_sum (fun m (_ : m ∈ (Finset.univ : Finset M)) => hmode m)
    simp only [sub_mul, Finset.sum_sub_distrib] at hm
    rw [havgid] at havg
    simp only [sub_mul, Finset.sum_sub_distrib] at havg
    linarith
  have herr : (∑ m, δ m * power m) ≤
      (∑ m, δ m * ∑ d, (freq m d : ℝ)^2) * ∑ d, h d^2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro m _
    have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset D)
      (fun d => (freq m d : ℝ)) h
    calc
      δ m * power m ≤ δ m * ((∑ d, (freq m d : ℝ)^2) * ∑ d, h d^2) :=
        mul_le_mul_of_nonneg_left hc (hδ m)
      _ = _ := by ring
  unfold cosineMatrix
  rw [quadraticForm_sum_smul]
  change _ ≤ ∑ m, a m * Real.cos (center m + ∑ i, x i * vertex m i) * power m
  nlinarith [hlower, herr]

/-- Scalar companion of the matrix bound. This is used for every rod of
the same harmonic realization, with its own finite coefficient table. -/
theorem scalar_upper
    (a center R δ : M → ℝ) (vertex : M → I → ℝ)
    (rounded : M → I → I → I → ℚ) (remainder : M → ℚ)
    (U : ℝ) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    (hvertex : ∀ m i, |vertex m i| ≤ R m)
    (hround : ∀ m i j k, |(rounded m i j k : ℝ) -
      polar (vertex m) (a m * Real.cos (center m)) (-a m * Real.sin (center m))
        (-a m * Real.cos (center m)/2) (a m * Real.sin (center m)/6) i j k| ≤ δ m)
    (hremainder : ∀ m, |a m| * (R m)^4/24 ≤ (remainder m : ℝ))
    (hcoeff : ∀ i j k, (∑ m, ((rounded m i j k : ℝ) + (remainder m : ℝ))) ≤ U) :
    (∑ m, a m * Real.cos (center m + ∑ i, x i * vertex m i)) ≤ U + ∑ m, δ m := by
  have he (m : M) : a m * Real.cos (center m + ∑ i, x i * vertex m i) ≤
      average x (fun i j k => (rounded m i j k : ℝ)) + (remainder m : ℝ) + δ m := by
    have hb := (abs_le.mp (cosine_envelope_error x (vertex m) hx hsum
      (a m) (center m) (R m) (δ m) (hvertex m)
      (fun i j k => (rounded m i j k : ℝ)) (hround m))).2
    linarith [hremainder m]
  have hc := average_mono x hx
    (fun i j k => ∑ m, ((rounded m i j k : ℝ) + (remainder m : ℝ)))
    (fun _ _ _ => U) hcoeff
  rw [average_const x hsum, average_sum] at hc
  simp_rw [average_add, average_const x hsum] at hc
  have hsumle := Finset.sum_le_sum (fun m (_ : m ∈ (Finset.univ : Finset M)) => he m)
  simp only [Finset.sum_add_distrib] at hsumle hc
  linarith

variable [DecidableEq D]

/-- Exact rational LDL identities and positive rational pivots discharge
the finite matrix premises of `quadratic_lower`. The only real inequalities
left are individual phase/rounding bounds at finitely many table entries. -/
theorem quadratic_lower_of_ldl
    (freq : M → D → ℚ) (a center R δ : M → ℝ)
    (vertex : M → I → ℝ)
    (rounded : M → I → I → I → ℚ) (remainder : M → ℚ)
    (γ : ℚ) (x : I → ℝ) (h : D → ℝ)
    (l linv : I → I → I → Matrix D D ℚ)
    (pivots : I → I → I → D → ℚ)
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    (hδ : ∀ m, 0 ≤ δ m)
    (hvertex : ∀ m i, |vertex m i| ≤ R m)
    (hround : ∀ m i j k, |(rounded m i j k : ℝ) -
      polar (vertex m) (a m * Real.cos (center m)) (-a m * Real.sin (center m))
        (-a m * Real.cos (center m)/2) (a m * Real.sin (center m)/6) i j k| ≤ δ m)
    (hremainder : ∀ m, |a m| * (R m)^4/24 ≤ (remainder m : ℝ))
    (hfactor : ∀ i j k, coefficientMatrix freq rounded remainder i j k -
      γ • (1 : Matrix D D ℚ) =
        l i j k * Matrix.diagonal (pivots i j k) * (l i j k).transpose)
    (hinverse : ∀ i j k, l i j k * linv i j k = 1)
    (hpivots : ∀ i j k d, 0 < pivots i j k d) :
    ((γ : ℝ) - ∑ m, δ m * ∑ d, (freq m d : ℝ)^2) * ∑ d, h d^2 ≤
      quadraticForm (cosineMatrix freq a center vertex x) h := by
  apply quadratic_lower freq a center R δ vertex rounded remainder (γ : ℝ) x h
    hx hsum hδ hvertex hround hremainder
  intro i j k
  let B := coefficientMatrix freq rounded remainder i j k
  have hpos := rational_ldl_posDef (B - γ • (1 : Matrix D D ℚ))
    (l i j k) (linv i j k) (pivots i j k) (hfactor i j k) (hinverse i j k) (hpivots i j k)
  have hmap : ((B - γ • (1 : Matrix D D ℚ)).map ((↑) : ℚ → ℝ)) =
      B.map ((↑) : ℚ → ℝ) - (γ : ℝ) • (1 : Matrix D D ℝ) := by
    ext p q
    by_cases hpq : p = q
    · subst q
      simp [Matrix.map_apply]
    · simp [Matrix.map_apply, hpq]
  rw [hmap] at hpos
  have hn := hpos.posSemidef.dotProduct_mulVec_nonneg h
  change 0 ≤ quadraticForm (B.map ((↑) : ℚ → ℝ) - (γ : ℝ) • 1) h at hn
  rw [quadraticForm_sub_smul_one] at hn
  change (γ : ℝ) * ∑ d, h d^2 ≤ quadraticForm (B.map ((↑) : ℚ → ℝ)) h
  linarith

end
end DiskCovering.Energy.Analytic.BernsteinCosine

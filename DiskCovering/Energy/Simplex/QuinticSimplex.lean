module

public import DiskCovering.Energy.Simplex.SimplexBernstein
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic

@[expose] public section

/-! A degree-five affine cosine envelope on the simplex.

The basis is written with ordered five-tuples.  This is extensionally the
same simplex Bernstein partition as the unordered `Sym` presentation, but it
keeps the polarization identity transparent and leaves the finite table
adapter free to use its canonical unordered indices.
-/

namespace DiskCovering.Energy.Simplex.QuinticSimplex

open scoped BigOperators
open Set
noncomputable section

variable {I : Type*} [Fintype I]

def average5 (x : I → ℝ)
    (f : I → I → I → I → I → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, ∑ m,
    x i * x j * x k * x l * x m * f i j k l m

def polar5 (z : I → ℝ)
    (c₀ c₁ c₂ c₃ c₄ c₅ : ℝ)
    (i j k l m : I) : ℝ :=
  c₀ + c₁ / 5 * (z i + z j + z k + z l + z m) +
    c₂ / 10 * (z i*z j + z i*z k + z i*z l + z i*z m +
      z j*z k + z j*z l + z j*z m + z k*z l + z k*z m + z l*z m) +
    c₃ / 10 * (z i*z j*z k + z i*z j*z l + z i*z j*z m +
      z i*z k*z l + z i*z k*z m + z i*z l*z m +
      z j*z k*z l + z j*z k*z m + z j*z l*z m + z k*z l*z m) +
    c₄ / 5 * (z i*z j*z k*z l + z i*z j*z k*z m +
      z i*z j*z l*z m + z i*z k*z l*z m + z j*z k*z l*z m) +
    c₅ * z i*z j*z k*z l*z m

def cosine5 (c y : ℝ) : ℝ :=
  Real.cos c * (1 - y^2 / 2 + y^4 / 24) -
    Real.sin c * (y - y^3 / 6 + y^5 / 120)

theorem average5_add (x : I → ℝ)
    (f g : I → I → I → I → I → ℝ) :
    average5 x (fun i j k l m => f i j k l m + g i j k l m) =
      average5 x f + average5 x g := by
  simp [average5, mul_add, Finset.sum_add_distrib]

theorem average5_smul (x : I → ℝ)
    (f : I → I → I → I → I → ℝ) (c : ℝ) :
    average5 x (fun i j k l m => c * f i j k l m) = c * average5 x f := by
  unfold average5
  simp_rw [show ∀ i j k l m,
      x i*x j*x k*x l*x m*(c*f i j k l m) =
        c*(x i*x j*x k*x l*x m*f i j k l m) by intros; ring]
  simp_rw [← Finset.mul_sum]

theorem average5_separated (x f g h q r : I → ℝ) :
    average5 x (fun i j k l m => f i * g j * h k * q l * r m) =
      (∑ i, x i*f i) * (∑ j, x j*g j) * (∑ k, x k*h k) *
        (∑ l, x l*q l) * (∑ m, x m*r m) := by
  unfold average5
  have ht (i j k l m : I) :
      x i * x j * x k * x l * x m *
          (f i * g j * h k * q l * r m) =
        (x i*f i) * (x j*g j) * (x k*h k) *
          (x l*q l) * (x m*r m) := by ring
  simp_rw [ht]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

theorem polar5_representation (x z : I → ℝ) (hx : ∑ i, x i = 1)
    (c₀ c₁ c₂ c₃ c₄ c₅ : ℝ) :
    average5 x (polar5 z c₀ c₁ c₂ c₃ c₄ c₅) =
      c₀ + c₁ * (∑ i, x i*z i) +
        c₂ * (∑ i, x i*z i)^2 +
        c₃ * (∑ i, x i*z i)^3 +
        c₄ * (∑ i, x i*z i)^4 +
        c₅ * (∑ i, x i*z i)^5 := by
  let S : ℝ := ∑ i, x i*z i
  have hid : polar5 z c₀ c₁ c₂ c₃ c₄ c₅ = fun i j k l m =>
      c₀ * (1*1*1*1*1) +
      c₁/5 * (z i*1*1*1*1 + 1*z j*1*1*1 +
        1*1*z k*1*1 + 1*1*1*z l*1 + 1*1*1*1*z m) +
      c₂/10 * (z i*z j*1*1*1 + z i*1*z k*1*1 +
        z i*1*1*z l*1 + z i*1*1*1*z m +
        1*z j*z k*1*1 + 1*z j*1*z l*1 +
        1*z j*1*1*z m + 1*1*z k*z l*1 +
        1*1*z k*1*z m + 1*1*1*z l*z m) +
      c₃/10 * (z i*z j*z k*1*1 + z i*z j*1*z l*1 +
        z i*z j*1*1*z m + z i*1*z k*z l*1 +
        z i*1*z k*1*z m + z i*1*1*z l*z m +
        1*z j*z k*z l*1 + 1*z j*z k*1*z m +
        1*z j*1*z l*z m + 1*1*z k*z l*z m) +
      c₄/5 * (z i*z j*z k*z l*1 + z i*z j*z k*1*z m +
        z i*z j*1*z l*z m + z i*1*z k*z l*z m +
        1*z j*z k*z l*z m) +
      c₅ * (z i*z j*z k*z l*z m) := by
    funext i j k l m
    simp [polar5]
    ring
  rw [hid]
  simp_rw [average5_add, average5_smul, average5_separated]
  simp_rw [average5_add, average5_separated]
  have hconst : average5 x (fun _ _ _ _ _ => (1 : ℝ)) = 1 := by
    simpa [← Finset.mul_sum, hx] using
      average5_separated x (fun _ => 1) (fun _ => 1) (fun _ => 1)
        (fun _ => 1) (fun _ => 1)
  rw [hconst]
  simp only [mul_one]
  simp [hx]
  ring

theorem cosine5_representation (x z : I → ℝ) (hx : ∑ i, x i = 1)
    (a c : ℝ) :
    average5 x (polar5 z
      (a * Real.cos c) (-a * Real.sin c)
      (-a * Real.cos c / 2) (a * Real.sin c / 6)
      (a * Real.cos c / 24) (-a * Real.sin c / 120)) =
      a * cosine5 c (∑ i, x i*z i) := by
  rw [polar5_representation x z hx]
  unfold cosine5
  ring

theorem phase_abs_le (x z : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 1) (R : ℝ) (hz : ∀ i, |z i| ≤ R) :
    |∑ i, x i*z i| ≤ R := by
  calc
    _ ≤ ∑ i, |x i*z i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, x i * |z i| := by simp_rw [abs_mul, abs_of_nonneg (hx _)]
    _ ≤ ∑ i, x i * R := Finset.sum_le_sum
      (fun i _ => mul_le_mul_of_nonneg_left (hz i) (hx i))
    _ = R := by rw [← Finset.sum_mul, hsum, one_mul]

theorem average5_const (x : I → ℝ) (hx : ∑ i, x i = 1) (c : ℝ) :
    average5 x (fun _ _ _ _ _ => c) = c := by
  simpa [← Finset.sum_mul, hx] using
    average5_separated x (fun _ => c) (fun _ => 1) (fun _ => 1)
      (fun _ => 1) (fun _ => 1)

theorem average5_sum {J : Type*} [Fintype J] (x : I → ℝ)
    (f : J → I → I → I → I → I → ℝ) :
    average5 x (fun i j k l m => ∑ q, f q i j k l m) =
      ∑ q, average5 x (fun i j k l m => f q i j k l m) := by
  let G : I → I → I → I → I → J → ℝ := fun i j k l m q =>
    x i * x j * x k * x l * x m * f q i j k l m
  unfold average5
  simp only [Finset.mul_sum]
  change (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ q, G i j k l m q) =
    ∑ q, ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, G i j k l m q
  have hmq (i j k l : I) :
      (∑ m, ∑ q, G i j k l m q) = ∑ q, ∑ m, G i j k l m q := by
    exact Finset.sum_comm
  have hlq (i j k : I) :
      (∑ l, ∑ q, ∑ m, G i j k l m q) =
        ∑ q, ∑ l, ∑ m, G i j k l m q := by
    exact Finset.sum_comm
  have hkq (i j : I) :
      (∑ k, ∑ q, ∑ l, ∑ m, G i j k l m q) =
        ∑ q, ∑ k, ∑ l, ∑ m, G i j k l m q := by
    exact Finset.sum_comm
  have hjq (i : I) :
      (∑ j, ∑ q, ∑ k, ∑ l, ∑ m, G i j k l m q) =
        ∑ q, ∑ j, ∑ k, ∑ l, ∑ m, G i j k l m q := by
    exact Finset.sum_comm
  have hiq :
      (∑ i, ∑ q, ∑ j, ∑ k, ∑ l, ∑ m, G i j k l m q) =
        ∑ q, ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, G i j k l m q := by
    exact Finset.sum_comm
  simp_rw [hmq, hlq, hkq, hjq, hiq]

theorem average5_mono (x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (f g : I → I → I → I → I → ℝ)
    (hfg : ∀ i j k l m, f i j k l m ≤ g i j k l m) :
    average5 x f ≤ average5 x g := by
  unfold average5
  exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
    Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun l _ =>
      Finset.sum_le_sum (fun m _ => mul_le_mul_of_nonneg_left
        (hfg i j k l m)
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hx i) (hx j))
          (hx k)) (hx l)) (hx m)))))))

theorem average5_error (x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 1)
    (f g : I → I → I → I → I → ℝ) (δ : ℝ)
    (hδ : ∀ i j k l m, |f i j k l m - g i j k l m| ≤ δ) :
    |average5 x f - average5 x g| ≤ δ := by
  have hl := average5_mono x hx
    (fun i j k l m => g i j k l m - δ) f
    (fun i j k l m => by have h := (abs_le.mp (hδ i j k l m)).1; linarith)
  have hu := average5_mono x hx f
    (fun i j k l m => g i j k l m + δ)
    (fun i j k l m => by have h := (abs_le.mp (hδ i j k l m)).2; linarith)
  have hminus : average5 x (fun i j k l m => g i j k l m - δ) =
      average5 x g - δ := by
    rw [show (fun i j k l m => g i j k l m - δ) =
      (fun i j k l m => g i j k l m + -δ) by funext i j k l m; ring]
    rw [average5_add, average5_const x hsum]
    ring
  have hplus : average5 x (fun i j k l m => g i j k l m + δ) =
      average5 x g + δ := by
    rw [average5_add, average5_const x hsum]
  rw [hminus] at hl
  rw [hplus] at hu
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem cosine5_error (c y : ℝ) :
    |Real.cos (c + y) - cosine5 c y| ≤ |y|^6 / 720 := by
  by_cases hy : y = 0
  · simp [hy, cosine5]
  have hne : c ≠ c + y := by
    intro h
    apply hy
    linarith
  obtain ⟨z, _, hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.cos) (n := 5) hne Real.contDiff_cos.contDiffOn
  have hder (j : ℕ) : iteratedDerivWithin j Real.cos (uIcc c (c+y)) c =
      iteratedDeriv j Real.cos c :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
      Real.contDiff_cos.contDiffAt left_mem_uIcc
  rw [show 5 = 4 + 1 by omega, taylorWithinEval_succ,
    show 4 = 3 + 1 by omega, taylorWithinEval_succ,
    show 3 = 2 + 1 by omega, taylorWithinEval_succ,
    show 2 = 1 + 1 by omega, taylorWithinEval_succ,
    show 1 = 0 + 1 by omega, taylorWithinEval_succ,
    taylor_within_zero_eval] at hz
  simp only [hder] at hz
  norm_num [iteratedDeriv_succ, Real.deriv_cos, Real.deriv_sin,
    deriv_neg, cosine5, Nat.factorial] at hz
  have hsub : c + y - c = y := by ring
  have hpoly : cosine5 c y =
      Real.cos c + -(y * Real.sin c) - (1/2 * y^2 * Real.cos c) +
        (1/6 * y^3 * Real.sin c) + (1/24 * y^4 * Real.cos c) -
        (1/120 * y^5 * Real.sin c) := by
    simp [cosine5]
    ring
  have hhz : Real.cos (c + y) - cosine5 c y =
      -(Real.cos z * y^6) / 720 := by
    rw [hpoly]
    convert hz using 1
  rw [hhz]
  simp only [abs_div, abs_neg, abs_mul, abs_pow]
  norm_num [Nat.factorial]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one z))
    (by norm_num)

theorem cosine5_envelope_error (x z : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    (a c R δ : ℝ) (hz : ∀ i, |z i| ≤ R)
    (rounded : I → I → I → I → I → ℝ)
    (hround : ∀ i j k l m, |rounded i j k l m -
      polar5 z (a*Real.cos c) (-a*Real.sin c)
        (-a*Real.cos c/2) (a*Real.sin c/6)
        (a*Real.cos c/24) (-a*Real.sin c/120) i j k l m| ≤ δ) :
    |a * Real.cos (c + ∑ i, x i*z i) - average5 x rounded| ≤
      |a| * R^6/720 + δ := by
  have ht := cosine5_error c (∑ i, x i*z i)
  have hphase := phase_abs_le x z hx hsum R hz
  have hpoly : |a * Real.cos (c + ∑ i, x i*z i) -
      a * cosine5 c (∑ i, x i*z i)| ≤ |a| * R^6/720 := by
    rw [← mul_sub, abs_mul]
    have he := cosine5_error c (∑ i, x i*z i)
    have hp : |∑ i, x i*z i|^6 ≤ R^6 :=
      pow_le_pow_left₀ (abs_nonneg _) hphase 6
    calc
      |a| * |Real.cos (c + ∑ i, x i*z i) -
          cosine5 c (∑ i, x i*z i)| ≤
          |a| * (|∑ i, x i*z i|^6 / 720) :=
        mul_le_mul_of_nonneg_left he (abs_nonneg a)
      _ ≤ |a| * (R^6 / 720) := by
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hp (by norm_num)) (abs_nonneg a)
      _ = |a| * R^6 / 720 := by ring
  have hr := average5_error x hx hsum rounded
    (polar5 z (a*Real.cos c) (-a*Real.sin c)
      (-a*Real.cos c/2) (a*Real.sin c/6)
      (a*Real.cos c/24) (-a*Real.sin c/120)) δ hround
  rw [cosine5_representation x z hsum a c] at hr
  exact (abs_sub_le _ _ _).trans
    (add_le_add hpoly (by simpa [abs_sub_comm] using hr))

variable {M D : Type*} [Fintype M] [Fintype D]

def rankOne (v : D → ℝ) : Matrix D D ℝ := fun i j => v i * v j

theorem quadraticForm_rankOne (v h : D → ℝ) :
    DiskCovering.Energy.Simplex.SimplexBernstein.quadraticForm (rankOne v) h =
      (∑ i, v i * h i)^2 := by
  simp only [DiskCovering.Energy.Simplex.SimplexBernstein.quadraticForm, rankOne, dotProduct,
    Matrix.mulVec, pow_two, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def quinticCosineMatrix (freq : M → D → ℚ) (a center : M → ℝ)
    (vertex : M → I → ℝ) (x : I → ℝ) : Matrix D D ℝ :=
  ∑ m, (a m * Real.cos (center m + ∑ i, x i * vertex m i)) •
    rankOne (fun d => (freq m d : ℝ))

def quinticCoefficientMatrix (freq : M → D → ℚ)
    (rounded : M → I → I → I → I → I → ℚ)
    (remainder : M → ℚ) (i j k l m : I) : Matrix D D ℚ :=
  fun p q => ∑ u, (rounded u i j k l m - remainder u) *
    freq u p * freq u q

theorem quadraticForm_sum_smul_rankOne
    (q : M → ℝ) (v : M → D → ℝ) (h : D → ℝ) :
    DiskCovering.Energy.Simplex.SimplexBernstein.quadraticForm
        (∑ m, q m • rankOne (v m)) h =
      ∑ m, q m * (∑ i, v m i * h i)^2 := by
  simp only [DiskCovering.Energy.Simplex.SimplexBernstein.quadraticForm, Matrix.sum_mulVec,
    Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  change (∑ m, q m *
      DiskCovering.Energy.Simplex.SimplexBernstein.quadraticForm (rankOne (v m)) h) = _
  simp only [quadraticForm_rankOne]

omit [Fintype I] in
theorem quinticCoefficientMatrix_quadratic
    (freq : M → D → ℚ)
    (rounded : M → I → I → I → I → I → ℚ)
    (remainder : M → ℚ) (i j k l m : I) (h : D → ℝ) :
    DiskCovering.Energy.Simplex.SimplexBernstein.quadraticForm
        ((quinticCoefficientMatrix freq rounded remainder i j k l m).map
          ((↑) : ℚ → ℝ)) h =
      ∑ u, ((rounded u i j k l m : ℝ) - (remainder u : ℝ)) *
        (∑ d, (freq u d : ℝ) * h d)^2 := by
  have hm : (quinticCoefficientMatrix freq rounded remainder i j k l m).map
        ((↑) : ℚ → ℝ) =
      ∑ u, ((rounded u i j k l m : ℝ) - (remainder u : ℝ)) •
        rankOne (fun d => (freq u d : ℝ)) := by
    ext p q
    simp [quinticCoefficientMatrix, rankOne, Matrix.sum_apply,
      Matrix.smul_apply]
    apply Finset.sum_congr rfl
    intro u _
    ring
  rw [hm, quadraticForm_sum_smul_rankOne]

theorem quintic_quadratic_lower
    (freq : M → D → ℚ) (a center R δ : M → ℝ)
    (vertex : M → I → ℝ)
    (rounded : M → I → I → I → I → I → ℚ)
    (remainder : M → ℚ) (γ : ℝ) (x : I → ℝ) (h : D → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    (hδ : ∀ m, 0 ≤ δ m)
    (hvertex : ∀ m i, |vertex m i| ≤ R m)
    (hround : ∀ m i j k l q, |(rounded m i j k l q : ℝ) -
      polar5 (vertex m) (a m * Real.cos (center m))
        (-a m * Real.sin (center m))
        (-a m * Real.cos (center m)/2)
        (a m * Real.sin (center m)/6)
        (a m * Real.cos (center m)/24)
        (-a m * Real.sin (center m)/120) i j k l q| ≤ δ m)
    (hremainder : ∀ m, |a m| * (R m)^6/720 ≤ (remainder m : ℝ))
    (hcoeff : ∀ i j k l q,
      γ * ∑ d, h d^2 ≤
        DiskCovering.Energy.Simplex.SimplexBernstein.quadraticForm
          ((quinticCoefficientMatrix freq rounded remainder i j k l q).map
            ((↑) : ℚ → ℝ)) h) :
    (γ - ∑ m, δ m * ∑ d, (freq m d : ℝ)^2) * ∑ d, h d^2 ≤
      DiskCovering.Energy.Simplex.SimplexBernstein.quadraticForm
        (quinticCosineMatrix freq a center vertex x) h := by
  let power : M → ℝ := fun m =>
    (∑ d, (freq m d : ℝ) * h d)^2
  let coeff : I → I → I → I → I → ℝ := fun i j k l q =>
    ∑ m, ((rounded m i j k l q : ℝ) - (remainder m : ℝ)) * power m
  have hcoeff' : ∀ i j k l q, γ * ∑ d, h d^2 ≤ coeff i j k l q := by
    intro i j k l q
    simpa only [quinticCoefficientMatrix_quadratic, coeff, power] using
      hcoeff i j k l q
  have havg : γ * ∑ d, h d^2 ≤
      average5 x (fun i j k l q => coeff i j k l q) := by
    have hm := average5_mono x hx
      (fun _ _ _ _ _ => γ * ∑ d, h d^2) coeff hcoeff'
    rw [average5_const x hsum] at hm
    exact hm
  have hmode (m : M) :
      (average5 x (fun i j k l q => (rounded m i j k l q : ℝ)) -
        (remainder m : ℝ) - δ m) * power m ≤
        a m * Real.cos (center m + ∑ i, x i * vertex m i) * power m := by
    have he := cosine5_envelope_error x (vertex m) hx hsum
      (a m) (center m) (R m) (δ m) (hvertex m)
      (fun i j k l q => (rounded m i j k l q : ℝ)) (hround m)
    have hlow := (abs_le.mp he).1
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith [hremainder m]
  have havgid : average5 x (fun i j k l q => coeff i j k l q) =
      ∑ m, (average5 x (fun i j k l q =>
        (rounded m i j k l q : ℝ)) - (remainder m : ℝ)) * power m := by
    unfold coeff
    rw [average5_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [show (fun i j k l q =>
        ((rounded m i j k l q : ℝ) - (remainder m : ℝ)) * power m) =
      (fun i j k l q => power m *
        ((rounded m i j k l q : ℝ) - (remainder m : ℝ))) by
      funext i j k l q; ring]
    rw [average5_smul]
    have hsub : average5 x (fun i j k l q =>
        (rounded m i j k l q : ℝ) - (remainder m : ℝ)) =
        average5 x (fun i j k l q => (rounded m i j k l q : ℝ)) -
          (remainder m : ℝ) := by
      rw [show (fun i j k l q =>
          (rounded m i j k l q : ℝ) - (remainder m : ℝ)) =
        (fun i j k l q => (rounded m i j k l q : ℝ) +
          -(remainder m : ℝ)) by funext i j k l q; ring]
      rw [average5_add, average5_const x hsum]
      ring
    rw [hsub]
    ring
  have hlower :
      γ * ∑ d, h d^2 - ∑ m, δ m * power m ≤
        ∑ m, a m * Real.cos (center m + ∑ i, x i * vertex m i) * power m := by
    have hm := Finset.sum_le_sum
      (fun m (_ : m ∈ (Finset.univ : Finset M)) => hmode m)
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
      δ m * power m ≤ δ m *
          ((∑ d, (freq m d : ℝ)^2) * ∑ d, h d^2) :=
        mul_le_mul_of_nonneg_left hc (hδ m)
      _ = _ := by ring
  rw [havgid] at havg
  unfold quinticCosineMatrix
  rw [quadraticForm_sum_smul_rankOne]
  change _ ≤ ∑ m, a m * Real.cos (center m +
    ∑ i, x i * vertex m i) * power m
  nlinarith [hlower, herr]

theorem quintic_scalar_upper
    (a center R δ : M → ℝ) (vertex : M → I → ℝ)
    (rounded : M → I → I → I → I → I → ℚ)
    (remainder : M → ℚ) (U : ℝ) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    (hvertex : ∀ m i, |vertex m i| ≤ R m)
    (hround : ∀ m i j k l q, |(rounded m i j k l q : ℝ) -
      polar5 (vertex m) (a m * Real.cos (center m))
        (-a m * Real.sin (center m))
        (-a m * Real.cos (center m)/2)
        (a m * Real.sin (center m)/6)
        (a m * Real.cos (center m)/24)
        (-a m * Real.sin (center m)/120) i j k l q| ≤ δ m)
    (hremainder : ∀ m, |a m| * (R m)^6/720 ≤ (remainder m : ℝ))
    (hcoeff : ∀ i j k l q, ∑ m,
      ((rounded m i j k l q : ℝ) + (remainder m : ℝ)) ≤ U) :
    ∑ m, a m * Real.cos (center m + ∑ i, x i * vertex m i) ≤
      U + ∑ m, δ m := by
  have he (m : M) :
      a m * Real.cos (center m + ∑ i, x i * vertex m i) ≤
        average5 x (fun i j k l q => (rounded m i j k l q : ℝ)) +
          (remainder m : ℝ) + δ m := by
    have hb := (abs_le.mp (cosine5_envelope_error x (vertex m) hx hsum
      (a m) (center m) (R m) (δ m) (hvertex m)
      (fun i j k l q => (rounded m i j k l q : ℝ)) (hround m))).2
    linarith [hremainder m]
  have hc := average5_mono x hx
    (fun i j k l q => ∑ m, ((rounded m i j k l q : ℝ) + (remainder m : ℝ)))
    (fun _ _ _ _ _ => U) hcoeff
  rw [average5_const x hsum] at hc
  have hsumle := Finset.sum_le_sum
    (fun m (_ : m ∈ (Finset.univ : Finset M)) => he m)
  have hsumavg :
      ∑ m, average5 x (fun i j k l q =>
        (rounded m i j k l q : ℝ) + (remainder m : ℝ)) ≤ U := by
    have h := average5_sum x (fun m i j k l q =>
      (rounded m i j k l q : ℝ) + (remainder m : ℝ))
    rw [← h]
    exact hc
  have hsumavg' :
      ∑ m, (average5 x (fun i j k l q =>
        (rounded m i j k l q : ℝ)) + (remainder m : ℝ)) ≤ U := by
    have heq :
        (∑ m, (average5 x (fun i j k l q =>
          (rounded m i j k l q : ℝ)) + (remainder m : ℝ))) =
        ∑ m, average5 x (fun i j k l q =>
          (rounded m i j k l q : ℝ) + (remainder m : ℝ)) := by
      apply Finset.sum_congr rfl
      intro m _
      rw [average5_add, average5_const x hsum]
    rw [heq]
    exact hsumavg
  calc
    _ ≤ ∑ m, (average5 x (fun i j k l q =>
        (rounded m i j k l q : ℝ)) + (remainder m : ℝ) + δ m) := hsumle
    _ = (∑ m, (average5 x (fun i j k l q =>
        (rounded m i j k l q : ℝ)) + (remainder m : ℝ))) + ∑ m, δ m := by
      rw [Finset.sum_add_distrib]
    _ ≤ U + ∑ m, δ m := by
      have h := add_le_add_right hsumavg' (∑ m, δ m)
      simpa [add_comm, add_left_comm, add_assoc] using h

end
end DiskCovering.Energy.Simplex.QuinticSimplex

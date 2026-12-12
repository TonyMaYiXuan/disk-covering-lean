module

public import DiskCovering.Exact.Root.RationalContractionBounds
public import DiskCovering.N17.Root.SparseQuadratic

@[expose] public section

/-! Pure rational certificates for the actual root-isolation argument.
`check` contains no real-valued functions and no mathematical assumptions.
The data may be proposed by any external search; `sound` proves exactly
what the finite rational inequalities imply. -/

namespace DiskCovering.N17.Root.Certificate

open scoped BigOperators Matrix
open SparseQuadratic

structure Data (n : ℕ) where
  rows : Fin n → Row n
  center : Fin n → ℚ
  inverse : Matrix (Fin n) (Fin n) ℚ
  radius : ℚ

variable {n : ℕ}

def jacobian (a : Data n) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => jac (a.rows i) a.center j

def leftResidual (a : Data n) : Matrix (Fin n) (Fin n) ℚ :=
  1 - a.inverse * jacobian a

def rightResidual (a : Data n) : Matrix (Fin n) (Fin n) ℚ :=
  1 - jacobian a * a.inverse

def Conditions (a : Data n) : Prop :=
  0 ≤ a.radius ∧
  200000 * a.radius ≤ 1 / 4 ∧
  (∀ i, ∑ j, |a.inverse i j| ≤ 100) ∧
  (∀ i, ∑ j, |leftResidual a i j| ≤ 1 / 4) ∧
  (∀ i, ∑ j, |rightResidual a i j| ≤ 1 / 4) ∧
  (∀ i, mass (a.rows i).quadratic ≤ 1000) ∧
  (∀ i, |eval (a.rows i) a.center| ≤ a.radius / 200)

instance (a : Data n) : Decidable (Conditions a) := by
  unfold Conditions
  infer_instance

def check (a : Data n) : Bool := decide (Conditions a)

theorem conditions_of_check (a : Data n) (h : check a = true) : Conditions a :=
  of_decide_eq_true h

noncomputable def realCenter (a : Data n) : Fin n → ℝ := fun i => a.center i

noncomputable def realInverse (a : Data n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => a.inverse i j

noncomputable def realJacobian (a : Data n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => jac (a.rows i) (realCenter a) j

noncomputable def system (a : Data n) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => eval (a.rows i) x

noncomputable def remainder (a : Data n) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => quadraticEval (a.rows i).quadratic x

theorem realJacobian_cast (a : Data n) (i j : Fin n) :
    realJacobian a i j = (jacobian a i j : ℝ) :=
  jac_cast (a.rows i) a.center j

theorem leftResidual_cast (a : Data n) (i j : Fin n) :
    ((1 - realInverse a * realJacobian a) i j) = (leftResidual a i j : ℝ) :=
  Exact.Root.RationalContractionBounds.residual_cast (realInverse a) (realJacobian a)
    a.inverse (jacobian a) (fun _ _ => rfl) (realJacobian_cast a) i j

theorem rightResidual_cast (a : Data n) (i j : Fin n) :
    ((1 - realJacobian a * realInverse a) i j) = (rightResidual a i j : ℝ) :=
  Exact.Root.RationalContractionBounds.residual_cast (realJacobian a) (realInverse a)
    (jacobian a) a.inverse (realJacobian_cast a) (fun _ _ => rfl) i j

theorem real_inverse_bound (a : Data n)
    (h : ∀ i, ∑ j, |a.inverse i j| ≤ 100) :
    Exact.Matrix.HarmonicResponse.rowNorm (realInverse a) ≤ 100 := by
  simpa using Exact.Root.RationalContractionBounds.row_norm_le (realInverse a) a.inverse
    (fun _ _ => rfl) 100 (by norm_num) h

theorem real_left_bound (a : Data n)
    (h : ∀ i, ∑ j, |leftResidual a i j| ≤ 1 / 4) :
    Exact.Matrix.HarmonicResponse.rowNorm (1 - realInverse a * realJacobian a) ≤ (1 : ℝ) / 4 := by
  simpa using Exact.Root.RationalContractionBounds.row_norm_le _ _ (leftResidual_cast a)
    (1 / 4) (by norm_num) h

theorem real_right_bound (a : Data n)
    (h : ∀ i, ∑ j, |rightResidual a i j| ≤ 1 / 4) :
    Exact.Matrix.HarmonicResponse.rowNorm (1 - realJacobian a * realInverse a) ≤ (1 : ℝ) / 4 := by
  simpa using Exact.Root.RationalContractionBounds.row_norm_le _ _ (rightResidual_cast a)
    (1 / 4) (by norm_num) h

theorem real_seed_bound (a : Data n) (hρ : 0 ≤ a.radius)
    (hY : ∀ i, ∑ j, |a.inverse i j| ≤ 100)
    (hF : ∀ i, |eval (a.rows i) a.center| ≤ a.radius / 200) :
    ‖realInverse a *ᵥ system a (realCenter a)‖ ≤ (a.radius : ℝ) / 2 := by
  have hFR : ‖system a (realCenter a)‖ ≤ (a.radius : ℝ) / 200 := by
    simpa using Exact.Root.RationalContractionBounds.vector_norm_le (system a (realCenter a))
      (fun i => eval (a.rows i) a.center) (fun i => eval_cast (a.rows i) a.center)
      (a.radius / 200) (div_nonneg hρ (by norm_num)) hF
  calc
    _ ≤ Exact.Matrix.HarmonicResponse.rowNorm (realInverse a) * ‖system a (realCenter a)‖ :=
      Matrix.linfty_opNorm_mulVec _ _
    _ ≤ 100 * ((a.radius : ℝ) / 200) :=
      mul_le_mul (real_inverse_bound a hY) hFR (norm_nonneg _) (by norm_num)
    _ = _ := by ring

/-- A checked finite certificate gives existence and uniqueness for the
real equations on its entire closed coordinate box. -/
theorem sound (a : Data n) (h : check a = true) :
    ∃! x : Fin n → ℝ,
      (∀ i, |x i - (a.center i : ℝ)| ≤ (a.radius : ℝ)) ∧
      ∀ i, eval (a.rows i) x = 0 := by
  rcases conditions_of_check a h with ⟨hρ, hb, hY, hl, hr, hm, hf⟩
  have hρR : (0 : ℝ) ≤ (a.radius : ℝ) := by exact_mod_cast hρ
  have hbR : (200000 : ℝ) * (a.radius : ℝ) ≤ 1 / 4 := by
    have hi : ((200000 * a.radius : ℚ) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) :=
      Rat.cast_le.mpr hb
    simpa only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_div, Rat.cast_one] using hi
  have hmass : ∀ i, (mass (a.rows i).quadratic : ℝ) ≤ 1000 := by
    intro i
    exact_mod_cast hm i
  have hq : ∀ u v : Fin n → ℝ,
      ‖u‖ ≤ (a.radius : ℝ) → ‖v‖ ≤ (a.radius : ℝ) →
      ‖remainder a u - remainder a v‖ ≤
        (2000 * (a.radius : ℝ)) * ‖u - v‖ := by
    intro u v hu hv
    change ‖(fun i => quadraticEval (a.rows i).quadratic u) -
      (fun i => quadraticEval (a.rows i).quadratic v)‖ ≤
      (2000 * (a.radius : ℝ)) * ‖u - v‖
    simpa only [show (2 : ℝ) * 1000 = 2000 by norm_num] using
      system_remainder_bound a.rows 1000 (a.radius : ℝ) (by norm_num)
        hρR hmass u v hu hv
  have he : ∀ u, system a (realCenter a + u) = system a (realCenter a) +
      realJacobian a *ᵥ u + remainder a u :=
    system_expansion a.rows (realCenter a)
  obtain ⟨x, hx, hu⟩ := Exact.Root.PolynomialContraction.exists_unique_zero
    (system a) (remainder a) (realCenter a) (realJacobian a) (realInverse a)
    (a.radius : ℝ) 100 (2000 * (a.radius : ℝ)) hρR he
    (real_left_bound a hl) (real_right_bound a hr) (real_inverse_bound a hY)
    (by positivity) (by nlinarith) hq (real_seed_bound a hρ hY hf)
  have hbox : ∀ y : Fin n → ℝ,
      y ∈ Metric.closedBall (realCenter a) (a.radius : ℝ) ↔
      ∀ i, |y i - (a.center i : ℝ)| ≤ (a.radius : ℝ) := by
    intro y
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hρR]
    simp only [Pi.sub_apply, realCenter, Real.norm_eq_abs]
  refine ⟨x, ⟨(hbox x).mp hx.1, ?_⟩, ?_⟩
  · intro i
    exact congrFun hx.2 i
  · intro y hy
    apply hu y
    refine ⟨(hbox y).mpr hy.1, ?_⟩
    funext i
    exact hy.2 i

end DiskCovering.N17.Root.Certificate

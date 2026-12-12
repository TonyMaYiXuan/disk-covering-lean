module

public import DiskCovering.Exact.Root.PolynomialExprBounds
public import DiskCovering.Exact.Root.RationalContractionBounds

@[expose] public section

/-! A pure rational acceptance test for arbitrary finite polynomial systems.
The generous fixed constants are proved sufficient on any certified box.
Actual data contain expressions and rational numbers only. -/

namespace DiskCovering.Exact.Root.PolynomialExprCertificate
open scoped BigOperators _root_.Matrix
open DiskCovering.Exact.Root.PolynomialExpr

structure Data (n : ℕ) where
  rows : Fin n → Expr n
  center : Fin n → ℚ
  inverse : Matrix (Fin n) (Fin n) ℚ
  radius : ℚ

variable {n : ℕ}

def jacobian (a : Data n) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => PolynomialExpr.Expr.eval (PolynomialExpr.Expr.partialDerivative j (a.rows i)) a.center

def leftResidual (a : Data n) : Matrix (Fin n) (Fin n) ℚ :=
  1 - a.inverse * jacobian a

def rightResidual (a : Data n) : Matrix (Fin n) (Fin n) ℚ :=
  1 - jacobian a * a.inverse

def Conditions (a : Data n) : Prop :=
  0 ≤ a.radius ∧ a.radius ≤ 1 ∧
  1000000000000000000000000 * a.radius ≤ 1 / 4 ∧
  (∀ i, |a.center i| ≤ 3) ∧
  (∀ i, ∑ j, |a.inverse i j| ≤ 1000000) ∧
  (∀ i, ∑ j, |leftResidual a i j| ≤ 1 / 4) ∧
  (∀ i, ∑ j, |rightResidual a i j| ≤ 1 / 4) ∧
  (∀ i, PolynomialExpr.Expr.curve (a.rows i) ≤ 1000000000000000000) ∧
  (∀ i, |PolynomialExpr.Expr.eval (a.rows i) a.center| ≤ a.radius / 2000000)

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
  fun i j => PolynomialExpr.Expr.eval (PolynomialExpr.Expr.partialDerivative j (a.rows i)) (realCenter a)
noncomputable def system (a : Data n) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => PolynomialExpr.Expr.eval (a.rows i) x
noncomputable def remainder (a : Data n) (h : Fin n → ℝ) : Fin n → ℝ :=
  fun i => PolynomialExpr.Expr.remainder (a.rows i) (realCenter a) h

theorem realJacobian_cast (a : Data n) (i j : Fin n) :
    realJacobian a i j = (jacobian a i j : ℝ) :=
  PolynomialExpr.Expr.eval_cast (PolynomialExpr.Expr.partialDerivative j (a.rows i)) a.center

theorem leftResidual_cast (a : Data n) (i j : Fin n) :
    ((1 - realInverse a * realJacobian a) i j) = (leftResidual a i j : ℝ) :=
  DiskCovering.Exact.Root.RationalContractionBounds.residual_cast (realInverse a) (realJacobian a)
    a.inverse (jacobian a) (fun _ _ => rfl) (realJacobian_cast a) i j

theorem rightResidual_cast (a : Data n) (i j : Fin n) :
    ((1 - realJacobian a * realInverse a) i j) = (rightResidual a i j : ℝ) :=
  DiskCovering.Exact.Root.RationalContractionBounds.residual_cast (realJacobian a) (realInverse a)
    (jacobian a) a.inverse (realJacobian_cast a) (fun _ _ => rfl) i j

theorem real_inverse_bound (a : Data n)
    (h : ∀ i, ∑ j, |a.inverse i j| ≤ 1000000) :
    Matrix.HarmonicResponse.rowNorm (realInverse a) ≤ 1000000 := by
  simpa using DiskCovering.Exact.Root.RationalContractionBounds.row_norm_le (realInverse a) a.inverse
    (fun _ _ => rfl) 1000000 (by norm_num) h

theorem real_left_bound (a : Data n)
    (h : ∀ i, ∑ j, |leftResidual a i j| ≤ 1 / 4) :
    Matrix.HarmonicResponse.rowNorm (1 - realInverse a * realJacobian a) ≤ (1 : ℝ) / 4 := by
  simpa using DiskCovering.Exact.Root.RationalContractionBounds.row_norm_le _ _ (leftResidual_cast a)
    (1 / 4) (by norm_num) h

theorem real_right_bound (a : Data n)
    (h : ∀ i, ∑ j, |rightResidual a i j| ≤ 1 / 4) :
    Matrix.HarmonicResponse.rowNorm (1 - realJacobian a * realInverse a) ≤ (1 : ℝ) / 4 := by
  simpa using DiskCovering.Exact.Root.RationalContractionBounds.row_norm_le _ _ (rightResidual_cast a)
    (1 / 4) (by norm_num) h

theorem real_seed_bound (a : Data n) (hρ : 0 ≤ a.radius)
    (hY : ∀ i, ∑ j, |a.inverse i j| ≤ 1000000)
    (hF : ∀ i, |PolynomialExpr.Expr.eval (a.rows i) a.center| ≤ a.radius / 2000000) :
    ‖realInverse a *ᵥ system a (realCenter a)‖ ≤ (a.radius : ℝ) / 2 := by
  have hFR : ‖system a (realCenter a)‖ ≤ (a.radius : ℝ) / 2000000 := by
    simpa using DiskCovering.Exact.Root.RationalContractionBounds.vector_norm_le (system a (realCenter a))
      (fun i => PolynomialExpr.Expr.eval (a.rows i) a.center) (fun i => PolynomialExpr.Expr.eval_cast (a.rows i) a.center)
      (a.radius / 2000000) (div_nonneg hρ (by norm_num)) hF
  calc
    _ ≤ Matrix.HarmonicResponse.rowNorm (realInverse a) * ‖system a (realCenter a)‖ :=
      Matrix.linfty_opNorm_mulVec _ _
    _ ≤ 1000000 * ((a.radius : ℝ) / 2000000) :=
      mul_le_mul (real_inverse_bound a hY) hFR (norm_nonneg _) (by norm_num)
    _ = _ := by ring

theorem system_expansion (a : Data n) (h : Fin n → ℝ) :
    system a (realCenter a + h) = system a (realCenter a) +
      realJacobian a *ᵥ h + remainder a h := by
  funext i
  exact PolynomialExpr.Expr.expansion (a.rows i) (realCenter a) h

/-- Every analytic assumption of Banach is derived from the finite check.
The result is uniqueness in the full closed coordinate box, including its
boundary, for the original (unpreconditioned) polynomial equations. -/
theorem sound (a : Data n) (h : check a = true) :
    ∃! x : Fin n → ℝ,
      x ∈ Metric.closedBall (realCenter a) (a.radius : ℝ) ∧ system a x = 0 := by
  rcases conditions_of_check a h with ⟨hρ, hρ1, hb, hc, hY, hl, hr, hm, hf⟩
  have hρR : (0 : ℝ) ≤ (a.radius : ℝ) := by exact_mod_cast hρ
  have hρ1R : (a.radius : ℝ) ≤ 1 := by exact_mod_cast hρ1
  have hcR : ∀ i, |realCenter a i| ≤ 3 := by
    intro i
    change |(a.center i : ℝ)| ≤ 3
    exact_mod_cast hc i
  have hbR : (1000000000000000000000000 : ℝ) * (a.radius : ℝ) ≤ 1 / 4 := by
    have hbCast : (((1000000000000000000000000 : ℚ) * a.radius : ℚ) : ℝ) ≤
        ((1 / 4 : ℚ) : ℝ) := Rat.cast_le.mpr hb
    norm_num only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_div, Rat.cast_one] at hbCast
    exact hbCast
  have hmass : ∀ i, (PolynomialExpr.Expr.curve (a.rows i) : ℝ) ≤ 1000000000000000000 := by
    intro i
    exact_mod_cast hm i
  have hq : ∀ u v : Fin n → ℝ,
      ‖u‖ ≤ (a.radius : ℝ) → ‖v‖ ≤ (a.radius : ℝ) →
      ‖remainder a u - remainder a v‖ ≤
        (1000000000000000000 * (a.radius : ℝ)) * ‖u - v‖ := by
    intro u v hu hv
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    change |PolynomialExpr.Expr.remainder (a.rows i) (realCenter a) u -
      PolynomialExpr.Expr.remainder (a.rows i) (realCenter a) v| ≤ _
    exact (PolynomialExpr.Expr.remainder_lipschitz (a.rows i) (realCenter a) u v hcR
      hρR hρ1R hu hv).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hmass i) hρR) (norm_nonneg _))
  exact DiskCovering.Exact.Root.PolynomialContraction.exists_unique_zero (system a) (remainder a) (realCenter a)
    (realJacobian a) (realInverse a) (a.radius : ℝ) 1000000
    (1000000000000000000 * (a.radius : ℝ)) hρR (system_expansion a)
    (real_left_bound a hl) (real_right_bound a hr) (real_inverse_bound a hY)
    (by positivity) (by nlinarith) hq (real_seed_bound a hρ hY hf)

end DiskCovering.Exact.Root.PolynomialExprCertificate

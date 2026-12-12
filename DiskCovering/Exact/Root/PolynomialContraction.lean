module

public import DiskCovering.Exact.Root.RootIsolation
public import DiskCovering.Exact.Matrix.HarmonicResponse

@[expose] public section

/-! A finite-dimensional, derivative-free root certificate.  A polynomial
system is expanded exactly at its rational center; the only analytic step
is Banach's theorem on a closed ball.  Both inverse residuals are checked:
the right residual proves that the preconditioner is injective. -/

namespace DiskCovering.Exact.Root.PolynomialContraction

open scoped BigOperators _root_.Matrix NNReal
open _root_.Matrix

variable {n : ℕ}

noncomputable def matrixLinear (Y : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x := Y *ᵥ x
  map_add' x y := Matrix.mulVec_add Y x y
  map_smul' a x := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change Y i j * (a * x j) = a * (Y i j * x j)
    ring

theorem matrixLinear_apply (Y : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    matrixLinear Y x = Y *ᵥ x := rfl

theorem preconditioner_injective
    (Y J : Matrix (Fin n) (Fin n) ℝ)
    (hres : Matrix.HarmonicResponse.rowNorm (1 - J * Y) ≤ (1 : ℝ) / 4) :
    Function.Injective (matrixLinear Y) := by
  have hu := Matrix.HarmonicResponse.isUnit_of_inverse_residual Y J hres
    (by norm_num : (1 : ℝ) / 4 < 1)
  exact Matrix.mulVec_injective_iff_isUnit.mpr hu

theorem centered_expansion
    (F Q : (Fin n → ℝ) → (Fin n → ℝ))
    (c : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (hexpand : ∀ h, F (c + h) = F c + J *ᵥ h + Q h)
    (x : Fin n → ℝ) :
    F x = F c + J *ᵥ (x - c) + Q (x - c) := by
  have h : c + (x - c) = x := by abel
  simpa only [h] using hexpand (x - c)

theorem map_difference
    (F Q : (Fin n → ℝ) → (Fin n → ℝ))
    (c : Fin n → ℝ) (J Y : Matrix (Fin n) (Fin n) ℝ)
    (hexpand : ∀ h, F (c + h) = F c + J *ᵥ h + Q h)
    (x y : Fin n → ℝ) :
    preconditioned F (matrixLinear Y) x -
        preconditioned F (matrixLinear Y) y =
      (1 - Y * J) *ᵥ (x - y) - Y *ᵥ (Q (x - c) - Q (y - c)) := by
  have hx := centered_expansion F Q c J hexpand x
  have hy := centered_expansion F Q c J hexpand y
  simp only [preconditioned, matrixLinear_apply, hx, hy,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.sub_mulVec,
    Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  abel

/-- The polynomial remainder needs only a Lipschitz bound on the one actual
box. No differentiability hypotheses and no interval-zero assertions occur. -/
theorem lipschitz_on_ball
    (F Q : (Fin n → ℝ) → (Fin n → ℝ))
    (c : Fin n → ℝ) (J Y : Matrix (Fin n) (Fin n) ℝ)
    (ρ M L : ℝ)
    (hexpand : ∀ h, F (c + h) = F c + J *ᵥ h + Q h)
    (hleft : Matrix.HarmonicResponse.rowNorm (1 - Y * J) ≤ (1 : ℝ) / 4)
    (hY : Matrix.HarmonicResponse.rowNorm Y ≤ M)
    (_hL : 0 ≤ L)
    (hbudget : (1 : ℝ) / 4 + M * L ≤ 1 / 2)
    (hquad : ∀ h k, ‖h‖ ≤ ρ → ‖k‖ ≤ ρ →
      ‖Q h - Q k‖ ≤ L * ‖h - k‖)
    {x y : Fin n → ℝ}
    (hx : x ∈ Metric.closedBall c ρ) (hy : y ∈ Metric.closedBall c ρ) :
    ‖preconditioned F (matrixLinear Y) x -
        preconditioned F (matrixLinear Y) y‖ ≤ (1 : ℝ) / 2 * ‖x - y‖ := by
  have hx' : ‖x - c‖ ≤ ρ := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
  have hy' : ‖y - c‖ ≤ ρ := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hy
  have hq := hquad (x - c) (y - c) hx' hy'
  have hdiff : (x - c) - (y - c) = x - y := by abel
  rw [hdiff] at hq
  have hM : 0 ≤ M := (Matrix.HarmonicResponse.rowNorm_nonneg Y).trans hY
  rw [map_difference F Q c J Y hexpand]
  calc
    ‖(1 - Y * J) *ᵥ (x - y) - Y *ᵥ (Q (x - c) - Q (y - c))‖ ≤
        ‖(1 - Y * J) *ᵥ (x - y)‖ + ‖Y *ᵥ (Q (x - c) - Q (y - c))‖ :=
      norm_sub_le _ _
    _ ≤ Matrix.HarmonicResponse.rowNorm (1 - Y * J) * ‖x - y‖ +
        Matrix.HarmonicResponse.rowNorm Y * ‖Q (x - c) - Q (y - c)‖ :=
      add_le_add (Matrix.linfty_opNorm_mulVec _ _) (Matrix.linfty_opNorm_mulVec _ _)
    _ ≤ ((1 : ℝ) / 4) * ‖x - y‖ + M * (L * ‖x - y‖) :=
      add_le_add (mul_le_mul_of_nonneg_right hleft (norm_nonneg _))
        (mul_le_mul hY hq (norm_nonneg _) hM)
    _ = ((1 : ℝ) / 4 + M * L) * ‖x - y‖ := by ring
    _ ≤ ((1 : ℝ) / 2) * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right hbudget (norm_nonneg _)

/-- Soundness of a polynomial Banach certificate with deliberately loose
constants.  Exact finite arithmetic supplies every numerical hypothesis. -/
theorem exists_unique_zero
    (F Q : (Fin n → ℝ) → (Fin n → ℝ))
    (c : Fin n → ℝ) (J Y : Matrix (Fin n) (Fin n) ℝ)
    (ρ M L : ℝ) (hρ : 0 ≤ ρ)
    (hexpand : ∀ h, F (c + h) = F c + J *ᵥ h + Q h)
    (hleft : Matrix.HarmonicResponse.rowNorm (1 - Y * J) ≤ (1 : ℝ) / 4)
    (hright : Matrix.HarmonicResponse.rowNorm (1 - J * Y) ≤ (1 : ℝ) / 4)
    (hY : Matrix.HarmonicResponse.rowNorm Y ≤ M)
    (hL : 0 ≤ L)
    (hbudget : (1 : ℝ) / 4 + M * L ≤ 1 / 2)
    (hquad : ∀ h k, ‖h‖ ≤ ρ → ‖k‖ ≤ ρ →
      ‖Q h - Q k‖ ≤ L * ‖h - k‖)
    (hseed : ‖Y *ᵥ F c‖ ≤ ρ / 2) :
    ∃! x : Fin n → ℝ, x ∈ Metric.closedBall c ρ ∧ F x = 0 := by
  let T := preconditioned F (matrixLinear Y)
  have hc : c ∈ Metric.closedBall c ρ := Metric.mem_closedBall_self hρ
  have hTc : ‖T c - c‖ ≤ ρ / 2 := by
    have he : T c - c = -(Y *ᵥ F c) := by
      dsimp [T, preconditioned, matrixLinear]
      abel
    simpa only [he, norm_neg] using hseed
  have hlip : ∀ x ∈ Metric.closedBall c ρ, ∀ y ∈ Metric.closedBall c ρ,
      ‖T x - T y‖ ≤ (1 : ℝ) / 2 * ‖x - y‖ := by
    intro x hx y hy
    exact lipschitz_on_ball F Q c J Y ρ M L hexpand hleft hY hL hbudget hquad hx hy
  have hmap : Set.MapsTo T (Metric.closedBall c ρ) (Metric.closedBall c ρ) := by
    intro x hx
    have hx' : ‖x - c‖ ≤ ρ := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    have htri := norm_sub_le_norm_sub_add_norm_sub (T x) (T c) c
    have hp := hlip x hx c hc
    rw [Metric.mem_closedBall, dist_eq_norm]
    linarith
  have hcontract : ContractingWith (1 / 2 : ℝ≥0) (hmap.restrict T _ _) := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x y
    change dist (T x.val) (T y.val) ≤ (↑(1 / 2 : ℝ≥0)) * dist x.val y.val
    simpa only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
      hlip x.val x.property y.val y.property
  obtain ⟨x, hx, hu⟩ := exists_unique_zero_of_contraction F (matrixLinear Y)
    (preconditioner_injective Y J hright) (Metric.closedBall c ρ) (1 / 2)
    Metric.isClosed_closedBall.isComplete hmap hcontract ⟨c, hc⟩
  refine ⟨x.val, ⟨x.property, hx⟩, ?_⟩
  intro y hy
  exact congrArg Subtype.val (hu ⟨y, hy.1⟩ hy.2)

end DiskCovering.Exact.Root.PolynomialContraction

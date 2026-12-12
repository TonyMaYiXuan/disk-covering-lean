module

public import DiskCovering.N17.Root.RecoveryDefinition
meta import DiskCovering.N17.Root.RecoveryDefinition
public import DiskCovering.N17.Root.Binding
meta import DiskCovering.N17.Root.Binding

@[expose] public section

/-! Full 157-coordinate enclosure in the original accepted box.  A uniform
polynomial estimate covers every real point of the 81-box; the finite gate
checks the original 157 centers, not rounded or surrogate geometry. -/

namespace DiskCovering.N17.Root

open SparseQuadratic

def recoveryBoxCheck : Bool := decide (
  (∀ i : Fin 81, |Actual.center i| ≤ 1) ∧
  (∀ i : Fin 157,
    linearMass (RecoveryData.rows i).linear + 4 * mass (RecoveryData.rows i).quadratic ≤ 10) ∧
  (∀ i : Fin 157,
    |eval (RecoveryData.rows i) Actual.center - OriginalData.center i| +
      10 * Actual.boxRadius ≤ OriginalData.boxRadius))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recoveryBoxCheck_true : recoveryBoxCheck = true := by native_decide

theorem recovered_box {z : Fin 81 → ℝ} (hz : RootSpec z) :
    OriginalData.Box (recovered z) := by
  have hchecks := of_decide_eq_true recoveryBoxCheck_true
  change (∀ i : Fin 81, |Actual.center i| ≤ 1) ∧
    (∀ i : Fin 157,
      linearMass (RecoveryData.rows i).linear + 4 * mass (RecoveryData.rows i).quadratic ≤ 10) ∧
    (∀ i : Fin 157,
      |eval (RecoveryData.rows i) Actual.center - OriginalData.center i| +
        10 * Actual.boxRadius ≤ OriginalData.boxRadius) at hchecks
  rcases hchecks with ⟨hc, hm, ht⟩
  let c : Fin 81 → ℝ := fun i => Actual.center i
  have hρ : (0 : ℝ) ≤ (Actual.boxRadius : ℝ) := by
    norm_num [Actual.boxRadius, boxNumerator, boxDenominator]
  have hρ1 : (Actual.boxRadius : ℝ) ≤ 1 := by
    norm_num [Actual.boxRadius, boxNumerator, boxDenominator]
  have hcenter : ‖c‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    change |(Actual.center i : ℝ)| ≤ 1
    exact_mod_cast hc i
  have hdelta : ‖z - c‖ ≤ (Actual.boxRadius : ℝ) := by
    apply (pi_norm_le_iff_of_nonneg hρ).mpr
    intro i
    simpa only [Pi.sub_apply, c, Real.norm_eq_abs, actual_center_binding,
      actual_boxRadius_binding] using hz.1 i
  have hz2 : ‖z‖ ≤ 2 := by
    have he : z = (z - c) + c := by abel
    have h := norm_add_le (z - c) c
    rw [← he] at h
    linarith
  have hc2 : ‖c‖ ≤ 2 := by linarith
  intro i
  have heval := eval_difference_bound (RecoveryData.rows i) z c hz2 hc2
  have hmass : (linearMass (RecoveryData.rows i).linear : ℝ) +
      4 * (mass (RecoveryData.rows i).quadratic : ℝ) ≤ 10 := by
    exact_mod_cast hm i
  have herr : |recovered z i - eval (RecoveryData.rows i) c| ≤
      10 * (Actual.boxRadius : ℝ) :=
    heval.trans ((mul_le_mul_of_nonneg_right hmass (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hdelta (by norm_num)))
  have htransport : |eval (RecoveryData.rows i) c - (OriginalData.center i : ℝ)| +
      10 * (Actual.boxRadius : ℝ) ≤ (OriginalData.boxRadius : ℝ) := by
    simp only [c, eval_cast]
    exact_mod_cast ht i
  have htri := abs_add_le (recovered z i - eval (RecoveryData.rows i) c)
    (eval (RecoveryData.rows i) c - (OriginalData.center i : ℝ))
  have he : (recovered z i - eval (RecoveryData.rows i) c) +
      (eval (RecoveryData.rows i) c - (OriginalData.center i : ℝ)) =
      recovered z i - (OriginalData.center i : ℝ) := by ring
  rw [he] at htri
  change |recovered z i - (OriginalData.center i : ℝ)| ≤ (OriginalData.boxRadius : ℝ)
  linarith

end DiskCovering.N17.Root

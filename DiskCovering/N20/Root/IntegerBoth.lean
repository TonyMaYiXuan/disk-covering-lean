module

public import DiskCovering.N20.Root.IntegerBounds

@[expose] public section

/-! Shared preparation and integer row checks for the two actual root boxes. -/
namespace DiskCovering.N20.Root.IntegerRuntime

open scoped BigOperators

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem cast_budget (U W X Y R : ℤ) :
    (2 * R * U + 2 * X * W ≤ R * Y * X) ↔
      (2 * (R : ℚ) * (U : ℚ) + 2 * ((X : ℚ) * (W : ℚ)) ≤
        (R : ℚ) * ((Y : ℚ) * (X : ℚ))) := by
  constructor
  · intro h
    have hc : (((2 * R * U + 2 * X * W : ℤ) : ℚ) ≤ ((R * Y * X : ℤ) : ℚ)) := by
      exact_mod_cast h
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, mul_assoc] using hc
  · intro h
    have hc : (((2 * R * U + 2 * X * W : ℤ) : ℚ) ≤ ((R * Y * X : ℤ) : ℚ)) := by
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, mul_assoc] using h
    exact_mod_cast hc

theorem rationalMass_nonneg (i : Fin 198) : 0 ≤ rationalMass i := by
  unfold rationalMass
  apply Finset.sum_nonneg
  intro k _
  apply mul_nonneg (abs_nonneg _)
  have h := (PolynomialData.polynomials k).curvature_nonneg
  exact_mod_cast h

theorem rowBounds_iff (i : Fin 198) :
    prepare.rowBounds i = true ↔
      rationalRow Data.tinyRadius i ∧ rationalRow Data.largeRadius i := by
  have hx : (0 : ℚ) < qx := by exact_mod_cast qx_pos
  have hy : (0 : ℚ) < qy := by exact_mod_cast qy_pos
  have hd : (0 : ℚ) < (qy : ℚ) * (qx : ℚ) := mul_pos hy hx
  have hd2 : (0 : ℚ) < (qy : ℚ) * (qx : ℚ)^2 := mul_pos hy (sq_pos_of_pos hx)
  have hR80 : (0 : ℚ) < (10 : ℚ)^80 := by positivity
  have hR60 : (0 : ℚ) < (10 : ℚ)^60 := by positivity
  have hcorr := correction_clear (rationalResidual i)
    ((qy : ℚ) * (qx : ℚ)^2) ((10 : ℚ)^80) hd2 hR80
  rw [← residual_scale i] at hcorr
  have hmass : (qx : ℚ) * (curvatureInt i : ℚ) =
      rationalMass i * ((qy : ℚ) * (qx : ℚ)) := by
    rw [curvature_scale]
    ring
  have hbudget := budget_clear (rationalError i) (rationalMass i)
    ((qy : ℚ) * (qx : ℚ)) ((10 : ℚ)^60) hd hR60
  rw [← error_scale i, ← hmass] at hbudget
  have hcorrCast :
      (2 * 10^80 * residualInt i ≤ qy * qx^2) ↔
        (2 * (10 : ℚ)^80 * (residualInt i : ℚ) ≤ (qy : ℚ) * (qx : ℚ)^2) := by
    norm_cast
  have hbudgetCast :
      (2 * 10^60 * errorInt i + 2 * qx * curvatureInt i ≤ 10^60 * qy * qx) ↔
        (2 * (10 : ℚ)^60 * (errorInt i : ℚ) + 2 * ((qx : ℚ) * (curvatureInt i : ℚ)) ≤
          (10 : ℚ)^60 * ((qy : ℚ) * (qx : ℚ))) := by
    have h := cast_budget (errorInt i) (curvatureInt i) qx qy (10^60)
    norm_num at h ⊢
    exact h
  unfold Prepared.rowBounds
  rw [components_eq]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [hcorrCast, hbudgetCast]
  rw [show (2 * (10 : ℚ)^80 * (residualInt i : ℚ) ≤ (qy : ℚ) * (qx : ℚ)^2) ↔
      rationalResidual i ≤ Data.tinyRadius / 2 by
        simpa only [Data.tinyRadius] using hcorr]
  rw [show (2 * (10 : ℚ)^60 * (errorInt i : ℚ) + 2 * ((qx : ℚ) * (curvatureInt i : ℚ)) ≤
        (10 : ℚ)^60 * ((qy : ℚ) * (qx : ℚ))) ↔
      rationalError i + Data.largeRadius * rationalMass i ≤ 1 / 2 by
        simpa only [Data.largeRadius] using hbudget]
  exact (both_rows_monotone Data.tinyRadius Data.largeRadius (rationalResidual i)
    (rationalError i) (rationalMass i) Data.tinyRadius_le_largeRadius
    (rationalMass_nonneg i)).symm

def checkInteger : Bool :=
  let prepared := prepare
  (List.finRange 198).all fun i => prepared.rowBounds i

theorem checkInteger_iff : checkInteger = true ↔
    Checker.check Actual.certificate80 = true ∧ Checker.check Actual.certificate60 = true := by
  change checkInteger = true ↔
    Checker.check (Actual.certificate Data.tinyRadius) = true ∧
      Checker.check (Actual.certificate Data.largeRadius) = true
  rw [check_iff_rows Data.tinyRadius, check_iff_rows Data.largeRadius]
  simp only [Data.tinyRadius_pos, Data.largeRadius_pos, true_and]
  simp only [checkInteger, List.all_eq_true, List.mem_finRange, true_implies,
    rowBounds_iff, forall_and]

theorem checkInteger_sound (h : checkInteger = true) :
    ∃ x : Vector, x ∈ Actual.tinyBox ∧ x ∈ Actual.largeBox ∧ equations x = 0 ∧
      (∀ y ∈ Actual.tinyBox, equations y = 0 → y = x) ∧
      (∀ y ∈ Actual.largeBox, equations y = 0 → y = x) := by
  have hc := checkInteger_iff.mp h
  exact Actual.exists_same_root_of_checks hc.1 hc.2

end DiskCovering.N20.Root.IntegerRuntime

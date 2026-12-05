module

public import DiskCovering.N20.Root.IntegerCheckerBridge

@[expose] public section

/-! Exact denominator clearing and monotonicity for the two root-box bounds. -/
namespace DiskCovering.N20.Root.IntegerRuntime

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem correction_clear (v d R : ℚ) (hd : 0 < d) (hR : 0 < R) :
    2 * R * (v * d) ≤ d ↔ v ≤ (1 / R) / 2 := by
  have hR0 : R ≠ 0 := ne_of_gt hR
  have htwo : 0 < 2 * R := by positivity
  have hright : v ≤ (1 / R) / 2 ↔ v * (2 * R) ≤ 1 := by
    have hfrac : (1 / R) / 2 = 1 / (2 * R) := by field_simp
    rw [hfrac, le_div_iff₀ htwo]
  calc
    2 * R * (v * d) ≤ d ↔ (v * (2 * R)) * d ≤ 1 * d := by
      constructor <;> intro h <;> nlinarith
    _ ↔ v * (2 * R) ≤ 1 := mul_le_mul_iff_left₀ hd
    _ ↔ v ≤ (1 / R) / 2 := hright.symm

theorem budget_clear (e m d R : ℚ) (hd : 0 < d) (hR : 0 < R) :
    2 * R * (e * d) + 2 * (m * d) ≤ R * d ↔
      e + (1 / R) * m ≤ 1 / 2 := by
  have hR0 : R ≠ 0 := ne_of_gt hR
  have htwo : 0 < 2 * R := by positivity
  have hid : (e + (1 / R) * m) * (2 * R) = 2 * R * e + 2 * m := by
    field_simp
  have hhalf : (1 / 2 : ℚ) * (2 * R) = R := by ring
  have hright : e + (1 / R) * m ≤ 1 / 2 ↔ 2 * R * e + 2 * m ≤ R := by
    calc
      _ ↔ (e + (1 / R) * m) * (2 * R) ≤ (1 / 2 : ℚ) * (2 * R) :=
        (mul_le_mul_iff_left₀ htwo).symm
      _ ↔ _ := by rw [hid, hhalf]
  calc
    2 * R * (e * d) + 2 * (m * d) ≤ R * d ↔
        (2 * R * e + 2 * m) * d ≤ R * d := by
      constructor <;> intro h <;> nlinarith
    _ ↔ 2 * R * e + 2 * m ≤ R := mul_le_mul_iff_left₀ hd
    _ ↔ e + (1 / R) * m ≤ 1 / 2 := hright.symm

theorem both_rows_monotone (tiny large residual err mass : ℚ)
    (hr : tiny ≤ large) (hm : 0 ≤ mass) :
    ((residual ≤ tiny / 2 ∧ err + tiny * mass ≤ 1 / 2) ∧
      (residual ≤ large / 2 ∧ err + large * mass ≤ 1 / 2)) ↔
    (residual ≤ tiny / 2 ∧ err + large * mass ≤ 1 / 2) := by
  have hmass : tiny * mass ≤ large * mass := mul_le_mul_of_nonneg_right hr hm
  constructor
  · intro h
    exact ⟨h.1.1, h.2.2⟩
  · intro h
    constructor <;> constructor <;> linarith [h.1, h.2]

end DiskCovering.N20.Root.IntegerRuntime

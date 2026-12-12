module

public import DiskCovering.N5.Lower.Energy.Network
public import DiskCovering.N5.Lower.Energy.Stress
public import DiskCovering.N5.Lower.Energy.Convexity
import Mathlib.Tactic

@[expose] public section

/-! Exact interval bounds for the reduced weights at the atlas configuration. -/

namespace DiskCovering.N5.Lower.Energy

open DiskCovering.N5.Lower.Energy.Network

noncomputable section

/-- The equilibrium rod weights evaluated at the exact contact root. -/
def candidateStress : Stress := ⟨stressW, stressT, stressV, stressS, stressE⟩

theorem candidateStress_positive : positive candidateStress := by
  obtain ⟨ht, hw, hv, hs, he⟩ := stress_weight_bounds
  change 0 < stressW ∧ 0 < stressT ∧ 0 < stressV ∧ 0 < stressS ∧ 0 < stressE
  exact ⟨(by norm_num : (0 : ℝ) < 1.0169).trans hw.1,
    (by norm_num : (0 : ℝ) < 0.5988).trans ht.1,
    (by norm_num : (0 : ℝ) < 1.1600).trans hv.1,
    (by norm_num : (0 : ℝ) < 0.9545).trans hs.1,
    (by norm_num : (0 : ℝ) < 0.3872).trans he.1⟩

theorem candidateWeights_bounds : EnergyConvexity.WeightBounds (pairWeights candidateStress) := by
  let S := candidateStress
  obtain ⟨ht, hw, hv, hs, he⟩ := stress_weight_bounds
  have hD : 2.6157 < sideSum S ∧ sideSum S < 2.6164 := by
    change 2.6157 < 1+stressW+stressT ∧ 1+stressW+stressT < 2.6164
    constructor <;> linarith only [hw.1, hw.2, ht.1, ht.2]
  have hG : 3.2745 < middleSum S ∧ middleSum S < 3.2761 := by
    change 3.2745 < 2*stressV+stressS ∧ 2*stressV+stressS < 3.2761
    constructor <;> linarith only [hv.1, hv.2, hs.1, hs.2]
  have hM₀ : 0.4577 < mu S 0 ∧ mu S 0 < 0.4581 := by
    change 0.4577 < 2*stressT/sideSum S ∧ 2*stressT/sideSum S < 0.4581
    have hnum : 1.1976 < 2*stressT ∧ 2*stressT < 1.1982 := by
      constructor <;> linarith only [ht.1, ht.2]
    have h := interval_div (by norm_num) (by norm_num) hnum hD
    constructor <;> linarith only [h.1, h.2]
  have hM₁ : 0.2327 < mu S 1 ∧ mu S 1 < 0.2331 := by
    change 0.2327 < stressW*stressT/sideSum S ∧ stressW*stressT/sideSum S < 0.2331
    have hnum := interval_mul (by norm_num) (by norm_num) hw ht
    have h := interval_div (by norm_num) (by norm_num) hnum hD
    constructor <;> linarith only [h.1, h.2]
  have hM₂ : 0.3379 < mu S 2 ∧ mu S 2 < 0.3385 := by
    change 0.3379 < stressV*stressS/middleSum S ∧ stressV*stressS/middleSum S < 0.3385
    have hnum := interval_mul (by norm_num) (by norm_num) hv hs
    have h := interval_div (by norm_num) (by norm_num) hnum hG
    constructor <;> linarith only [h.1, h.2]
  have hM₃ : mu S 3 = mu S 2 := rfl
  have hM₄ : mu S 4 = mu S 1 := rfl
  have hH : 1.5989 < hubSum S ∧ hubSum S < 1.6013 := by
    simp only [hubSum, Fin.sum_univ_five, hM₃, hM₄]
    constructor <;> linarith only [hM₀.1, hM₀.2, hM₁.1, hM₁.2, hM₂.1, hM₂.2]
  have hx : 0.3886 < stressW/sideSum S ∧ stressW/sideSum S < 0.3890 := by
    have h := interval_div (by norm_num) (by norm_num) hw hD
    constructor <;> linarith only [h.1, h.2]
  have hy : 0.4107 < stressV^2/middleSum S ∧ stressV^2/middleSum S < 0.4113 := by
    have h := interval_div (by norm_num) (by norm_num) (interval_sq (by norm_num) hv) hG
    constructor <;> linarith only [h.1, h.2]
  have h01 := interval_div (by norm_num) (by norm_num)
    (interval_mul (by norm_num) (by norm_num) hM₀ hM₁) hH
  have h02 := interval_div (by norm_num) (by norm_num)
    (interval_mul (by norm_num) (by norm_num) hM₀ hM₂) hH
  have h12 := interval_div (by norm_num) (by norm_num)
    (interval_mul (by norm_num) (by norm_num) hM₁ hM₂) hH
  have h11 := interval_div (by norm_num) (by norm_num)
    (interval_mul (by norm_num) (by norm_num) hM₁ hM₁) hH
  have h22 := interval_div (by norm_num) (by norm_num)
    (interval_mul (by norm_num) (by norm_num) hM₂ hM₂) hH
  have e01 : 0.450 ≤ stressW/sideSum S + mu S 0*mu S 1/hubSum S := by
    linarith only [hx.1, h01.1]
  have e02 : mu S 0*mu S 2/hubSum S ≤ 0.100 := by linarith only [h02.2]
  have e12 : 0.430 ≤ stressE + mu S 1*mu S 2/hubSum S := by
    linarith only [he.1, h12.1]
  have e13 : mu S 1*mu S 2/hubSum S ≤ 0.052 := by linarith only [h12.2]
  have e14 : mu S 1*mu S 1/hubSum S ≤ 0.036 := by linarith only [h11.2]
  have e23 : 0.475 ≤ stressV^2/middleSum S + mu S 2*mu S 2/hubSum S := by
    linarith only [hy.1, h22.1]
  have e24 : mu S 2*mu S 1/hubSum S ≤ 0.052 := by rwa [mul_comm]
  have e34 : 0.430 ≤ stressE + mu S 2*mu S 1/hubSum S := by rwa [mul_comm (mu S 2)]
  refine ⟨pairWeights_nonneg candidateStress_positive, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact e01
  · change 0 + mu S 0*mu S 2/hubSum S ≤ 0.100
    rwa [zero_add]
  · change 0 + mu S 0*mu S 2/hubSum S ≤ 0.100
    rwa [zero_add]
  · exact e01
  · exact e12
  · change 0 + mu S 1*mu S 2/hubSum S ≤ 0.052
    rwa [zero_add]
  · change 0 + mu S 1*mu S 1/hubSum S ≤ 0.036
    rwa [zero_add]
  · exact e23
  · change 0 + mu S 2*mu S 1/hubSum S ≤ 0.052
    rwa [zero_add]
  · exact e34

end
end DiskCovering.N5.Lower.Energy

module

public import DiskCovering.N18.Lower.Classification.Capacity

@[expose] public section

/-! Derivative-free monotonicity on the full physical domain. It permits a
finite interval certificate to prove the four complete-domain support lines
without making global concavity an additional premise of those lines. -/

namespace DiskCovering.N18.Lower.Classification.Capacity
open Root (arcCapA_lt_sixth thresholdU thresholdU_pos)

noncomputable section

private def radical (a : ℝ) : ℝ :=
  (thresholdU : ℝ) ^ 2 - Real.sin (Real.pi * a) ^ 2

private def support (a : ℝ) : ℝ :=
  Real.cos (Real.pi * a) + Real.sqrt (radical a)

private theorem angle_range {kind : Kind} {a : ℝ} (ha : a ∈ domain kind) :
    0 ≤ Real.pi * a ∧ Real.pi * a < Real.pi / 6 := by
  have hlo := mul_nonneg Real.pi_pos.le ha.1
  have hhi := mul_lt_mul_of_pos_left (ha.2.1.trans_lt arcCapA_lt_sixth) Real.pi_pos
  constructor
  · exact hlo
  · nlinarith

private theorem sin_nonneg {kind : Kind} {a : ℝ} (ha : a ∈ domain kind) :
    0 ≤ Real.sin (Real.pi * a) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (angle_range ha).1
    (by linarith [(angle_range ha).2, Real.pi_pos])

private theorem radical_nonneg {kind : Kind} {a : ℝ} (ha : a ∈ domain kind) :
    0 ≤ radical a := by
  have hs := ha.2.2.1
  have hs0 := sin_nonneg ha
  have hu := thresholdU_pos
  dsimp [radical]
  nlinarith

private theorem support_pos {kind : Kind} {a : ℝ} (ha : a ∈ domain kind) :
    0 < support a := by
  have hc : 0 < Real.cos (Real.pi * a) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(angle_range ha).1, Real.pi_pos],
      by linarith [(angle_range ha).2, Real.pi_pos]⟩
  dsimp [support]
  linarith [Real.sqrt_nonneg (radical a)]

private theorem scaledRadius_eq_div {kind : Kind} {a : ℝ}
    (ha : a ∈ domain kind) :
    scaledRadius a = ((1 - (thresholdU : ℝ) ^ 2) / support a) / (thresholdU : ℝ) := by
  have hs := Real.sq_sqrt (radical_nonneg ha)
  have ht := Real.sin_sq_add_cos_sq (Real.pi * a)
  have hden := ne_of_gt (support_pos ha)
  have hbarrier : Real.cos (Real.pi * a) - Real.sqrt (radical a) =
      (1 - (thresholdU : ℝ) ^ 2) / support a := by
    apply (eq_div_iff hden).2
    dsimp [support, radical] at *
    nlinarith
  change (Real.cos (Real.pi * a) - Real.sqrt (radical a)) / (thresholdU : ℝ) = _
  rw [hbarrier]

theorem scaledRadius_monotone {kind : Kind} {a b : ℝ}
    (ha : a ∈ domain kind) (hb : b ∈ domain kind) (hab : a ≤ b) :
    scaledRadius a ≤ scaledRadius b := by
  have haR := angle_range ha
  have hbR := angle_range hb
  have hangle := mul_le_mul_of_nonneg_left hab Real.pi_pos.le
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi haR.1
    (by linarith [hbR.2, Real.pi_pos] : Real.pi * b ≤ Real.pi) hangle
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [haR.1, Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi * a)
    (by linarith [hbR.2, Real.pi_pos] : Real.pi * b ≤ Real.pi / 2) hangle
  have hrad : radical b ≤ radical a := by
    have hsa := sin_nonneg ha
    have hsb := sin_nonneg hb
    dsimp [radical]
    nlinarith
  have hroot := Real.sqrt_le_sqrt hrad
  have hsup : support b ≤ support a := by
    dsimp [support]
    linarith
  have hnum : 0 ≤ 1 - (thresholdU : ℝ) ^ 2 := by norm_num [thresholdU]
  have hdiv := div_le_div_of_nonneg_left hnum (support_pos hb) hsup
  rw [scaledRadius_eq_div ha, scaledRadius_eq_div hb]
  exact div_le_div_of_nonneg_right hdiv thresholdU_pos.le

theorem value_antitone (kind : Kind) : AntitoneOn (value kind) (domain kind) := by
  intro a ha b hb hab
  have hT := scaledRadius_monotone ha hb hab
  have hapos : 0 < scaledRadius a - 1 := by linarith [ha.2.2.2.1]
  have hbpos : 0 < scaledRadius b - 1 := by linarith [hb.2.2.2.1]
  have hinv : (scaledRadius b - 1)⁻¹ ≤ (scaledRadius a - 1)⁻¹ :=
    (inv_le_inv₀ hbpos hapos).2 (by linarith)
  have hf := div_le_div_of_nonneg_right (Real.arcsin_le_arcsin hinv) Real.pi_pos.le
  cases kind with
  | F => exact hf
  | J =>
    have hhalf : (scaledRadius a - 1) / 2 ≤ (scaledRadius b - 1) / 2 := by linarith
    have hj := div_le_div_of_nonneg_right (Real.arcsin_le_arcsin hhalf) Real.pi_pos.le
    dsimp [value]
    linarith

end
end DiskCovering.N18.Lower.Classification.Capacity

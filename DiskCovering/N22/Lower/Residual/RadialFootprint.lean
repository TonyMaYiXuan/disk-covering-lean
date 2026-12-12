module

public import DiskCovering.N22.Lower.Residual.BallEndpoint
public import DiskCovering.N22.Lower.Residual.ScalarPointCertificate

@[expose] public section

/-!
# Actual circular footprint and exact monotone resource bounds

The real arccosine is clamped by its mathematical definition.  Thus the
formula is zero past the exterior tangency, without a separately guessed
tail.  The negative cosine parameters of the small D4 circle are allowed.
-/

namespace DiskCovering.N22.Lower.Residual.RadialFootprint

open DiskCovering.N22.Lower.Residual.BallEndpoint Exact.Interval

noncomputable def footprint (q d : ℝ) : ℝ :=
  Real.arccos (cosLaw d 1 q) / Real.pi

theorem footprint_nonneg (q d : ℝ) : 0 ≤ footprint q d :=
  div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le

theorem footprint_antitone {q lo d : ℝ} (hq : 0 < q) (hlo : 0 < lo)
    (hmon : q ^ 2 ≤ lo ^ 2 + 1) (hd : lo ≤ d) :
    footprint q d ≤ footprint q lo := by
  have harg := cosLaw_mono_radius (b := (1 : ℝ)) hlo hq hd (by simpa using hmon)
  exact div_le_div_of_nonneg_right (Real.arccos_le_arccos harg) Real.pi_pos.le

theorem footprint_zero {q d : ℝ} (hq : 0 < q) (hd : 1 + q ≤ d) :
    footprint q d = 0 := by
  have hd0 : 0 < d := by linarith
  have harg : 1 ≤ cosLaw d 1 q := by
    unfold cosLaw
    apply (le_div_iff₀ (by positivity : 0 < 2 * d * q)).mpr
    have hgap : 0 ≤ d - q - 1 := by linarith
    have hpos : 0 ≤ d - q + 1 := by linarith
    nlinarith [mul_nonneg hgap hpos]
  simp only [footprint, Real.arccos_of_one_le harg, zero_div]

structure Certificate where
  circle : ℚ
  lower : ℚ
  upper : ℚ
  cosine : Bounds

def check (c : Certificate) : Bool :=
  decide (0 < c.circle ∧ 0 < c.lower ∧ c.circle ^ 2 ≤ c.lower ^ 2 + 1 ∧ 0 ≤ c.upper) &&
  (decide (1 + c.circle ≤ c.lower) ||
    (Exact.Interval.RationalTrig.checkCosTurn (c.upper / 2) c.cosine.lo c.cosine.hi &&
     decide (c.upper ≤ 1 ∧ c.cosine.hi ≤
       (c.lower ^ 2 + c.circle ^ 2 - 1) / (2 * c.lower * c.circle))))

theorem check_sound (c : Certificate) (hc : check c = true)
    (d : ℝ) (hd : (c.lower : ℝ) ≤ d) :
    footprint (c.circle : ℝ) d ≤ (c.upper : ℝ) := by
  have hh := hc
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hh
  rcases hh with ⟨⟨hq, hlo, hmon, hu0⟩, htail | ⟨hcos, hu1, hcoslaw⟩⟩
  · have hqR : (0 : ℝ) < c.circle := by exact_mod_cast hq
    have hdR : 1 + (c.circle : ℝ) ≤ d := by
      have ht : 1 + (c.circle : ℝ) ≤ (c.lower : ℝ) := by exact_mod_cast htail
      exact ht.trans hd
    rw [footprint_zero hqR hdR]
    exact_mod_cast hu0
  · have hqR : (0 : ℝ) < c.circle := by exact_mod_cast hq
    have hloR : (0 : ℝ) < c.lower := by exact_mod_cast hlo
    have hmonR : (c.circle : ℝ) ^ 2 ≤ (c.lower : ℝ) ^ 2 + 1 := by exact_mod_cast hmon
    have hupper0 : (0 : ℝ) ≤ c.upper := by exact_mod_cast hu0
    have hupper1 : (c.upper : ℝ) ≤ 1 := by exact_mod_cast hu1
    have hbound : (c.cosine.hi : ℝ) ≤ cosLaw (c.lower : ℝ) 1 (c.circle : ℝ) := by
      unfold cosLaw
      exact_mod_cast hcoslaw
    have hcosreal := (DiskCovering.N22.Lower.Residual.ScalarPointCertificate.cos_pi_contains c.upper c.cosine hcos).2.trans hbound
    have harc := Real.arccos_le_arccos hcosreal
    rw [Real.arccos_cos (by positivity : 0 ≤ Real.pi * (c.upper : ℝ))
      (by nlinarith [Real.pi_pos] : Real.pi * (c.upper : ℝ) ≤ Real.pi)] at harc
    have hpoint : footprint (c.circle : ℝ) (c.lower : ℝ) ≤ (c.upper : ℝ) := by
      unfold footprint
      apply (div_le_iff₀ Real.pi_pos).mpr
      nlinarith
    exact (footprint_antitone hqR hloR hmonR hd).trans hpoint

noncomputable def paired (d : ℝ) : ℝ := footprint (9 / 10) d + (11 / 10) * footprint (11 / 10) d
noncomputable def small (d : ℝ) : ℝ := footprint (1 / 5) d

def radialFloor : ℚ := (DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalU)⁻¹ - 3

theorem radialFloor_pos : (0 : ℝ) < radialFloor := by
  norm_num [radialFloor, DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalU]

theorem radialFloor_eq : (radialFloor : ℝ) = U⁻¹ - 3 := by
  norm_num [radialFloor, DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalU, U]

end DiskCovering.N22.Lower.Residual.RadialFootprint

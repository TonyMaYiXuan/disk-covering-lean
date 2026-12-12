module

public import DiskCovering.N23.Lower.Geometry.SharedEarPhase
public import DiskCovering.Energy.Analytic.ConcaveSupportCertificate

@[expose] public section

/-! The radial ingredient in the homogeneous normal-face phase bound.
All angles in this file are radians. The two sine factors may be scaled
or held at pi/2: their zero endpoint derivative is retained explicitly.
This file contains continuous real proofs and no finite matrix data. -/
namespace DiskCovering.N23.Lower.Geometry.NormalHomogeneous

noncomputable section

abbrev halfDomain : Set ℝ := Set.Icc (0 : ℝ) (Real.pi / 2)
abbrev positiveHalfDomain : Set ℝ := Set.Ioc (0 : ℝ) (Real.pi / 2)

def elastic (x : ℝ) : ℝ := x * Real.cos x / Real.sin x

theorem sine_pos {x : ℝ} (hx : x ∈ positiveHalfDomain) : 0 < Real.sin x :=
  Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith only [hx.2, Real.pi_pos])

theorem cosine_nonneg {x : ℝ} (hx : x ∈ halfDomain) : 0 ≤ Real.cos x :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hx.1, Real.pi_pos], hx.2⟩

theorem sine_tangent {a x : ℝ} (ha : a ∈ halfDomain) (hx : x ∈ halfDomain) :
    Real.sin x ≤ Real.sin a + Real.cos a * (x - a) :=
  Energy.Analytic.ConcaveSupportCertificate.le_tangent DiskCovering.N23.Lower.Geometry.SharedEarPhase.sine_concave ha hx
    (Real.hasDerivAt_sin a)

theorem elastic_nonneg {x : ℝ} (hx : x ∈ positiveHalfDomain) : 0 ≤ elastic x :=
  div_nonneg (mul_nonneg hx.1.le (cosine_nonneg ⟨hx.1.le, hx.2⟩)) (sine_pos hx).le

theorem elastic_le_one {x : ℝ} (hx : x ∈ positiveHalfDomain) : elastic x ≤ 1 := by
  have h := sine_tangent ⟨hx.1.le, hx.2⟩
    (show (0 : ℝ) ∈ halfDomain by constructor <;> positivity)
  rw [Real.sin_zero] at h
  apply (div_le_one (sine_pos hx)).mpr
  nlinarith only [h]

theorem cosine_le_elastic {x : ℝ} (hx : x ∈ positiveHalfDomain) :
    Real.cos x ≤ elastic x := by
  apply (le_div_iff₀ (sine_pos hx)).mpr
  have hsin : Real.sin x ≤ x :=
    (le_abs_self _).trans ((Real.abs_sin_le_abs : |Real.sin x| ≤ |x|).trans_eq (abs_of_nonneg hx.1.le))
  have h := mul_le_mul_of_nonneg_right hsin
    (cosine_nonneg ⟨hx.1.le, hx.2⟩)
  nlinarith only [h]

theorem hasDerivAt_elastic {x : ℝ} (hx : x ∈ positiveHalfDomain) :
    HasDerivAt elastic ((Real.sin x * Real.cos x - x) / (Real.sin x)^2) x := by
  have hs := sine_pos hx
  have h := ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x)).div
    (Real.hasDerivAt_sin x) hs.ne'
  change HasDerivAt elastic _ x at h
  apply h.congr_deriv
  have hc := congrArg (fun z : ℝ => x * z) (Real.sin_sq_add_cos_sq x)
  have hn : (Real.cos x + x * -Real.sin x) * Real.sin x -
      (x * Real.cos x) * Real.cos x = Real.sin x * Real.cos x - x := by
    nlinarith only [hc]
  simp only [Pi.mul_apply, id_eq, one_mul, hn]

theorem elastic_antitone {a b : ℝ} (ha : 0 < a) (hb : b ≤ Real.pi / 2)
    (hab : a ≤ b) : elastic b ≤ elastic a := by
  have hdom (x : ℝ) (hx : x ∈ Set.Icc a b) : x ∈ positiveHalfDomain :=
    ⟨ha.trans_le hx.1, hx.2.trans hb⟩
  have hm : AntitoneOn elastic (Set.Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun x hx => (hasDerivAt_elastic (hdom x hx)).continuousAt.continuousWithinAt)
      (f' := fun x => (Real.sin x * Real.cos x - x) / (Real.sin x)^2)
    · intro x hx
      exact (hasDerivAt_elastic (hdom x (interior_subset hx))).hasDerivWithinAt
    · intro x hx
      have hd := hdom x (interior_subset hx)
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left (Real.cos_le_one x) (sine_pos hd).le
      have hsin : Real.sin x ≤ x :=
        (le_abs_self _).trans ((Real.abs_sin_le_abs : |Real.sin x| ≤ |x|).trans_eq (abs_of_nonneg hd.1.le))
      nlinarith only [hmul, hsin]
  exact hm ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- The logarithmic derivative needed when a product of two sines is
below the pi/3 threshold. In the case both source angles exceed the
result angle, both source sines are below one half. -/
theorem elastic_product {a b d : ℝ}
    (ha : a ∈ positiveHalfDomain) (hb : b ∈ positiveHalfDomain)
    (hd : d ∈ Set.Ioc (0 : ℝ) (Real.pi / 3))
    (hs : Real.sin d = 2 * Real.sin a * Real.sin b) :
    elastic d ≤ elastic a + elastic b := by
  have hdhalf : d ∈ positiveHalfDomain :=
    ⟨hd.1, by linarith only [hd.2, Real.pi_pos]⟩
  by_cases had : a ≤ d
  · have h := elastic_antitone ha.1 hdhalf.2 had
    linarith only [h, elastic_nonneg hb]
  · by_cases hbd : b ≤ d
    · have h := elastic_antitone hb.1 hdhalf.2 hbd
      linarith only [h, elastic_nonneg ha]
    · have hda : Real.sin d < Real.sin a :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two
          (by linarith only [hd.1, Real.pi_pos]) ha.2 (lt_of_not_ge had)
      have hdb : Real.sin d < Real.sin b :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two
          (by linarith only [hd.1, Real.pi_pos]) hb.2 (lt_of_not_ge hbd)
      have hsa : Real.sin a < 1 / 2 := by
        rw [hs] at hdb
        have h := (mul_lt_mul_iff_of_pos_right (sine_pos hb)).mp
          (show (2 * Real.sin a) * Real.sin b < 1 * Real.sin b by
            nlinarith only [hdb])
        linarith only [h]
      have hsb : Real.sin b < 1 / 2 := by
        rw [hs] at hda
        have h := (mul_lt_mul_iff_of_pos_right (sine_pos ha)).mp
          (show (2 * Real.sin b) * Real.sin a < 1 * Real.sin a by
            nlinarith only [hda])
        linarith only [h]
      have hca : (1 / 2 : ℝ) < Real.cos a := by
        have hc := Real.sin_sq_add_cos_sq a
        have h0 := cosine_nonneg ⟨ha.1.le, ha.2⟩
        have h1 := (sq_lt_sq₀ (sine_pos ha).le (by norm_num : (0 : ℝ) ≤ 1/2)).mpr hsa
        apply (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1/2) h0).mp
        nlinarith only [hc, h1]
      have hcb : (1 / 2 : ℝ) < Real.cos b := by
        have hc := Real.sin_sq_add_cos_sq b
        have h0 := cosine_nonneg ⟨hb.1.le, hb.2⟩
        have h1 := (sq_lt_sq₀ (sine_pos hb).le (by norm_num : (0 : ℝ) ≤ 1/2)).mpr hsb
        apply (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1/2) h0).mp
        nlinarith only [hc, h1]
      linarith only [elastic_le_one hdhalf, cosine_le_elastic ha,
        cosine_le_elastic hb, hca, hcb]

def phaseDenominator (q y : ℝ) : ℝ := elastic q + elastic y

def beta (q y : ℝ) : ℝ :=
  (Real.pi / 6) * (Real.cos q / Real.sin q) / phaseDenominator q y

def gamma (q y : ℝ) : ℝ :=
  (Real.pi / 6) * (Real.cos y / Real.sin y) / phaseDenominator q y

theorem phaseDenominator_pos {q y : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) (Real.pi / 2))
    (hy : y ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) : 0 < phaseDenominator q y := by
  have hsq := sine_pos ⟨hq.1, hq.2.le⟩
  have hsy := sine_pos ⟨hy.1, hy.2.le⟩
  have hcq := Real.cos_pos_of_mem_Ioo
    (show q ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) by
      exact ⟨by linarith only [hq.1, Real.pi_pos], hq.2⟩)
  have hcy := Real.cos_pos_of_mem_Ioo
    (show y ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) by
      exact ⟨by linarith only [hy.1, Real.pi_pos], hy.2⟩)
  exact add_pos (div_pos (mul_pos hq.1 hcq) hsq) (div_pos (mul_pos hy.1 hcy) hsy)

theorem prices_nonneg {q y : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) (Real.pi / 2))
    (hy : y ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    0 ≤ beta q y ∧ 0 ≤ gamma q y := by
  have hd := (phaseDenominator_pos hq hy).le
  have hqcos := cosine_nonneg ⟨hq.1.le, hq.2.le⟩
  have hycos := cosine_nonneg ⟨hy.1.le, hy.2.le⟩
  have hqsin := (sine_pos ⟨hq.1, hq.2.le⟩).le
  have hysin := (sine_pos ⟨hy.1, hy.2.le⟩).le
  unfold beta gamma
  constructor <;> positivity

/-- The supporting line on the threshold product follows from the two
ordinary sine tangents and a two-variable square. No logarithm is needed. -/
theorem threshold_line {q y a b : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) (Real.pi / 2))
    (hy : y ∈ Set.Ioo (0 : ℝ) (Real.pi / 2))
    (ha : a ∈ halfDomain) (hb : b ∈ halfDomain)
    (hprod : Real.sin q * Real.sin y ≤ Real.sin a * Real.sin b) :
    Real.pi / 6 ≤ beta q y * a + gamma q y * b := by
  have hsq := sine_pos ⟨hq.1, hq.2.le⟩
  have hsy := sine_pos ⟨hy.1, hy.2.le⟩
  have hsa : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi ha.1
    (by linarith only [ha.2, Real.pi_pos])
  have hsb : 0 ≤ Real.sin b := Real.sin_nonneg_of_nonneg_of_le_pi hb.1
    (by linarith only [hb.2, Real.pi_pos])
  let A := Real.sin a / Real.sin q
  let B := Real.sin b / Real.sin y
  have hA : 0 ≤ A := div_nonneg hsa hsq.le
  have hB : 0 ≤ B := div_nonneg hsb hsy.le
  have hAB : 1 ≤ A * B := by
    dsimp only [A, B]
    rw [div_mul_div_comm]
    exact (one_le_div (mul_pos hsq hsy)).mpr hprod
  have hsum : 2 ≤ A + B := by
    have h := sq_nonneg (A - B)
    nlinarith only [h, hAB, hA, hB]
  have hta := div_le_div_of_nonneg_right
    (sine_tangent ⟨hq.1.le, hq.2.le⟩ ha) hsq.le
  have htb := div_le_div_of_nonneg_right
    (sine_tangent ⟨hy.1.le, hy.2.le⟩ hb) hsy.le
  have hta' : A ≤ 1 + (Real.cos q / Real.sin q) * (a - q) := by
    dsimp only [A]
    rwa [add_div, div_self hsq.ne', ← div_mul_eq_mul_div] at hta
  have htb' : B ≤ 1 + (Real.cos y / Real.sin y) * (b - y) := by
    dsimp only [B]
    rwa [add_div, div_self hsy.ne', ← div_mul_eq_mul_div] at htb
  have hraw : phaseDenominator q y ≤
      (Real.cos q / Real.sin q) * a + (Real.cos y / Real.sin y) * b := by
    have h := hsum.trans (add_le_add hta' htb')
    unfold phaseDenominator elastic
    simp only [div_eq_mul_inv] at h ⊢
    nlinarith only [h]
  have hden := phaseDenominator_pos hq hy
  have hpay := mul_le_mul_of_nonneg_left hraw
    (div_nonneg (show 0 ≤ Real.pi / 6 by positivity) hden.le)
  have hleft : (Real.pi / 6 / phaseDenominator q y) * phaseDenominator q y =
      Real.pi / 6 := div_mul_cancel₀ _ hden.ne'
  calc
    Real.pi / 6 ≤ (Real.pi / 6 / phaseDenominator q y) *
        ((Real.cos q / Real.sin q) * a + (Real.cos y / Real.sin y) * b) := by
      simpa only [hleft] using hpay
    _ = _ := by
      unfold beta gamma
      simp only [div_eq_mul_inv]
      ring

/-- At one differentiable point of either piece of a clipped radial path,
the quotient of the resulting angle by the scale has nonnegative derivative.
The equalities haScale/hbScale include a held pi/2 endpoint because its
cosine is zero. -/
theorem angle_ratio_derivative_nonneg {a b da db x : ℝ}
    (_hx : 0 < x) (ha : a ∈ positiveHalfDomain) (hb : b ∈ positiveHalfDomain)
    (hp : 2 * Real.sin a * Real.sin b ≤ Real.sin (Real.pi / 3))
    (haScale : x * da * Real.cos a = a * Real.cos a)
    (hbScale : x * db * Real.cos b = b * Real.cos b) :
    (x * (2 * (Real.cos a * da * Real.sin b + Real.sin a * Real.cos b * db)) /
      Real.sqrt (1 - (2 * Real.sin a * Real.sin b)^2) -
      Real.arcsin (2 * Real.sin a * Real.sin b)) / x^2 ≥ 0 := by
  let z := 2 * Real.sin a * Real.sin b
  let d := Real.arcsin z
  have hz0 : 0 < z :=
    mul_pos (mul_pos (by norm_num) (sine_pos ha)) (sine_pos hb)
  have hsin3 : Real.sin (Real.pi / 3) < 1 := by
    have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (show -(Real.pi / 2) ≤ Real.pi / 3 by linarith only [Real.pi_pos])
      (le_refl (Real.pi / 2)) (show Real.pi / 3 < Real.pi / 2 by linarith only [Real.pi_pos])
    rwa [Real.sin_pi_div_two] at h
  have hz1 : z < 1 := hp.trans_lt hsin3
  have hd0 : 0 < d := Real.arcsin_pos.mpr hz0
  have hd3 : d ≤ Real.pi / 3 := by
    have h := Real.arcsin_le_arcsin hp
    rw [Real.arcsin_sin (by linarith only [Real.pi_pos])
      (by linarith only [Real.pi_pos])] at h
    exact h
  have hsd : Real.sin d = z := Real.sin_arcsin (by linarith only [hz0]) hz1.le
  have hcd : Real.cos d = Real.sqrt (1 - z^2) := Real.cos_arcsin z
  have hroot : 0 < Real.sqrt (1 - z^2) := by
    apply Real.sqrt_pos.mpr
    have h := mul_pos (sub_pos.mpr hz1) (show 0 < 1 + z by linarith only [hz0])
    nlinarith only [h]
  have h := elastic_product ha hb ⟨hd0, hd3⟩ hsd
  have hscaled := mul_le_mul_of_nonneg_right h hz0.le
  have hleft : elastic d * z = d * Real.cos d := by
    unfold elastic
    rw [← hsd, div_mul_cancel₀ _ (sine_pos ⟨hd0, by linarith only [hd3, Real.pi_pos]⟩).ne']
  have hright : (elastic a + elastic b) * z =
      x * (2 * (Real.cos a * da * Real.sin b + Real.sin a * Real.cos b * db)) := by
    calc
      _ = 2 * (a * Real.cos a) * Real.sin b +
          2 * Real.sin a * (b * Real.cos b) := by
        unfold elastic z
        field_simp [(sine_pos ha).ne', (sine_pos hb).ne']
      _ = 2 * (x * da * Real.cos a) * Real.sin b +
          2 * Real.sin a * (x * db * Real.cos b) := by rw [haScale, hbScale]
      _ = _ := by ring
  rw [hleft, hright, hcd] at hscaled
  apply div_nonneg _ (sq_nonneg x)
  apply sub_nonneg.mpr
  exact (le_div_iff₀ hroot).mpr hscaled

end
end DiskCovering.N23.Lower.Geometry.NormalHomogeneous

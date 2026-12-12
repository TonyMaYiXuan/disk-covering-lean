module

public import DiskCovering.N29.Lower.Residual.Orbit00Network
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.N29.Lower.Residual.Orbit00Network
meta import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Receiver00

open scoped BigOperators

noncomputable def normSq (a : Point) := a.1^2 + a.2^2
noncomputable def scalar (a b : Point) := a.1*b.1 + a.2*b.2
noncomputable def oriented (a b : Point) := a.1*b.2 - a.2*b.1
noncomputable def rotate (t : ℝ) (a : Point) : Point :=
  (Real.cos t * a.1 - Real.sin t * a.2, Real.sin t * a.1 + Real.cos t * a.2)
noncomputable def mean : ℝ := 2 * Real.pi * ((2/17 : ℚ) : ℝ)

structure OrderedAnchors (q : Anchor → Point) (g : Anchor → ℝ) : Prop where
  unit_length : ∀ i, normSq (q i) = 1
  nonnegative : ∀ i, 0 ≤ g i
  capped : ∀ i, g i ≤ 2 * Real.pi * cap
  degree_one : ∑ i, g i = 2 * Real.pi
  transport : ∀ i, q (next i) = rotate (g i) (q i)

private theorem rotate_add (t u : ℝ) (p : Point) :
    rotate u (rotate t p) = rotate (t+u) p := by
  ext <;> simp [rotate, Real.cos_add, Real.sin_add] <;> ring

private theorem rotated_pair (p : Point) (h : normSq p = 1) (t : ℝ) :
    scalar p (rotate t p) = Real.cos t ∧ oriented p (rotate t p) = Real.sin t := by
  unfold normSq at h
  constructor
  · calc
      _ = Real.cos t * (p.1^2 + p.2^2) := by unfold scalar rotate; ring
      _ = _ := by rw [h, mul_one]
  · calc
      _ = Real.sin t * (p.1^2 + p.2^2) := by unfold oriented rotate; ring
      _ = _ := by rw [h, mul_one]

/-- On the positive part of the centered gap domain, sin(x/2) ≥ .499 x
follows from the cubic Taylor minorant and x ≤ 4/25. -/
theorem centered_support {x : ℝ} (hx : x ≤ 4/25) :
    x ≤ Real.sin x + (27/500 : ℝ) * (1-Real.cos x) := by
  by_cases hn : x ≤ 0
  · linarith [Real.le_sin hn, Real.cos_le_one x]
  have h0 : 0 ≤ x := le_of_not_ge hn
  have h2 := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 4/25+x by linarith)
  have h3 := mul_nonneg h0 h2
  have hs := Real.sin_ge_sub_cube (show 0 ≤ x/2 by linarith)
  have hlo : (499/1000 : ℝ)*x ≤ Real.sin (x/2) := by nlinarith only [hs,h3,h0]
  have hsq := pow_le_pow_left₀ (show 0 ≤ (499/1000 : ℝ)*x by positivity) hlo 2
  have hc := Real.cos_two_mul_eq_one_sub (x/2)
  rw [show 2*(x/2)=x by ring] at hc
  have hcube := mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg x)
  nlinarith only [Real.sin_ge_sub_cube h0, hsq, hc, hcube, sq_nonneg x]

private theorem coefficient_bounds :
    |(pairRe : ℝ) - ((27/500 : ℝ)*Real.cos mean + Real.sin mean)/4| ≤ 1/10^12 ∧
    |(pairIm : ℝ) - (Real.cos mean - (27/500 : ℝ)*Real.sin mean)/4| ≤ 1/10^12 := by
  have hs := Exact.Interval.RationalTrig.sinTurnBounds_sound (2/17) sinLo sinHi (by native_decide)
  have hc := Exact.Interval.RationalTrig.cosTurnBounds_sound (2/17) cosLo cosHi (by native_decide)
  change (sinLo : ℝ) ≤ Real.sin mean ∧ Real.sin mean ≤ (sinHi : ℝ) at hs
  change (cosLo : ℝ) ≤ Real.cos mean ∧ Real.cos mean ≤ (cosHi : ℝ) at hc
  norm_num [sinLo, sinHi, cosLo, cosHi] at hs hc
  constructor <;> apply abs_le.mpr <;> constructor <;>
    norm_num [pairRe, pairIm] <;> linarith [hs.1, hs.2, hc.1, hc.2]

private theorem rounded_pair (t : ℝ) :
    (debit : ℝ) + 2 * (pairRe : ℝ) * Real.cos t - 2 * (pairIm : ℝ) * Real.sin t ≤
      -(Real.sin (t-mean) + (27/500 : ℝ)*(1-Real.cos (t-mean)))/2 := by
  let a := ((27/500 : ℝ)*Real.cos mean + Real.sin mean)/4
  let b := (Real.cos mean - (27/500 : ℝ)*Real.sin mean)/4
  have ba : |(pairRe : ℝ)-a| ≤ 1/10^12 := coefficient_bounds.1
  have bb : |(pairIm : ℝ)-b| ≤ 1/10^12 := coefficient_bounds.2
  have ha : |((pairRe : ℝ)-a)*Real.cos t| ≤ 1/10^12 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one t)).trans ba
  have hb : |((pairIm : ℝ)-b)*Real.sin t| ≤ 1/10^12 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one t)).trans bb
  have hid : -(Real.sin (t-mean)+(27/500 : ℝ)*(1-Real.cos (t-mean)))/2 =
      -27/1000 + 2*a*Real.cos t - 2*b*Real.sin t := by
    rw [Real.sin_sub, Real.cos_sub]
    dsimp [a,b]
    ring
  rw [hid]
  have h₁ := (abs_le.mp ha).2
  have h₂ := (abs_le.mp hb).1
  norm_num [debit]
  nlinarith only [h₁,h₂]

noncomputable def winding (q : Anchor → Point) : ℝ :=
  ∑ i, ((debit : ℝ) * normSq (q i) +
    2 * (pairRe : ℝ) * scalar (q i) (q (next (next i))) -
    2 * (pairIm : ℝ) * oriented (q i) (q (next (next i))))

theorem winding_nonpos {q : Anchor → Point} {g : Anchor → ℝ} (h : OrderedAnchors q g) :
    winding q ≤ 0 := by
  let t := fun i : Anchor => g i + g (next i)
  have hshift : (∑ i, g (next i)) = ∑ i, g i := Equiv.sum_comp (Equiv.addRight (1 : Anchor)) g
  have hsum : (∑ i, (t i - mean)) = 0 := by
    simp only [t, Finset.sum_sub_distrib, Finset.sum_add_distrib, hshift, h.degree_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mean]
    norm_num; ring
  have hpair (i : Anchor) : q (next (next i)) = rotate (t i) (q i) := by
    rw [h.transport (next i), h.transport i, rotate_add]
  have hs (i : Anchor) : (debit : ℝ)*normSq (q i) +
      2*(pairRe : ℝ)*scalar (q i) (q (next (next i))) -
      2*(pairIm : ℝ)*oriented (q i) (q (next (next i))) ≤ -(t i-mean)/2 := by
    have hc (k : Anchor) := h.capped k
    have hx : t i-mean ≤ 4/25 := by
      have h₁ := hc i
      have h₂ := hc (next i)
      norm_num [cap] at h₁ h₂
      dsimp [t,mean]
      push_cast
      linarith [Real.pi_lt_d2]
    rw [hpair i, (rotated_pair _ (h.unit_length i) (t i)).1,
      (rotated_pair _ (h.unit_length i) (t i)).2, h.unit_length i, mul_one]
    linarith [rounded_pair (t i), centered_support hx]
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hs i)
  simpa only [winding, ← Finset.sum_div, Finset.sum_neg_distrib, hsum, neg_zero, zero_div] using hh

end DiskCovering.N29.Lower.Residual.Receiver00

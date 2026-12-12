module

public import DiskCovering.N23.Root.Constants
public import DiskCovering.Energy.Analytic.CircleAnchorArea
public import DiskCovering.Energy.Analytic.PolarEnvelope
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.N23.Root.Constants
meta import DiskCovering.Energy.Analytic.CircleAnchorArea
meta import DiskCovering.Energy.Analytic.PolarEnvelope

@[expose] public section

/-! The N23 circle-anchor lower bound.  Two secants and an integer count
replace a majorization or extremal-configuration enumeration.  The angle
vector is never permuted or replaced in the public geometric theorem. -/

namespace DiskCovering.N23.Lower.Geometry.AnchorArea
open Root (areaLowerFloor gapCap)

open scoped BigOperators
open Set

noncomputable section

/-- A capped sum with residual `d` must pay at least `k+1` copies of `d`
after truncation.  The proof splits only on the number of entries above `d`.
It applies to the original vector, without any sorting operation. -/
theorem sum_min_lower {n : ℕ} (g : Fin n → ℝ) {c d : ℝ} (k : ℕ)
    (hd : 0 ≤ d) (hdc : d ≤ c)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ c)
    (hs : ∑ i, g i = (k : ℝ) * c + d) :
    ((k + 1 : ℕ) : ℝ) * d ≤ ∑ i, min (g i) d := by
  classical
  let large := Finset.univ.filter (fun i : Fin n => d ≤ g i)
  let indicator : Fin n → ℝ := fun i => if d ≤ g i then 1 else 0
  have hi : ∑ i, indicator i = (large.card : ℝ) := by
    simp [indicator, large]
  have hbudget : (k : ℝ) * c + d ≤
      (∑ i, min (g i) d) + (c - d) * (large.card : ℝ) := by
    have hpoint (i : Fin n) :
        g i ≤ min (g i) d + (c - d) * indicator i := by
      by_cases h : d ≤ g i
      · simp only [indicator, ite_eq_left h, min_eq_right h, mul_one]
        linarith [(hg i).2]
      · simp [indicator, h, min_eq_left (le_of_not_ge h)]
    have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpoint i)
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, hi, hs] using hh
  have hcount : (large.card : ℝ) * d ≤ ∑ i, min (g i) d := by
    have hpoint (i : Fin n) : indicator i * d ≤ min (g i) d := by
      by_cases h : d ≤ g i
      · simp [indicator, h]
      · simp only [indicator, ite_eq_right h, zero_mul]
        exact le_min (hg i).1 hd
    have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpoint i)
    simpa only [← Finset.sum_mul, hi] using hh
  by_cases hm : large.card ≤ k
  · have hmR : (large.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm
    have hp := mul_nonneg (sub_nonneg.mpr hmR) (sub_nonneg.mpr hdc)
    push_cast
    nlinarith
  · have hmR : ((k + 1 : ℕ) : ℝ) ≤ (large.card : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge hm)
    exact (mul_le_mul_of_nonneg_right hmR hd).trans hcount

/-- For a concave function vanishing at zero, the exact cap-and-residual
minimum follows from two chords and `sum_min_lower`. -/
theorem concave_cap_sum_lower {n : ℕ} (g : Fin n → ℝ)
    {f : ℝ → ℝ} {c d : ℝ} (k : ℕ)
    (hconc : ConcaveOn ℝ (Icc 0 c) f) (hzero : f 0 = 0)
    (hd : 0 < d) (hdc : d < c)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ c)
    (hs : ∑ i, g i = (k : ℝ) * c + d) :
    (k : ℝ) * f c + f d ≤ ∑ i, f (g i) := by
  have hc : 0 < c := hd.trans hdc
  have hcd : 0 < c - d := sub_pos.mpr hdc
  let a : ℝ := f d / d
  let b : ℝ := (f c - f d) / (c - d)
  let jump : ℝ := a - b
  have hcross : f c * d ≤ f d * c := by
    have hch := Energy.Analytic.PolarEnvelope.concave_chord_lower hconc hc
      (show d ∈ Icc 0 c from ⟨hd.le, hdc.le⟩) le_rfl le_rfl
    rw [hzero] at hch
    have hch' : (f c * d) / c ≤ f d := by
      simpa only [zero_add, sub_zero, div_mul_eq_mul_div] using hch
    exact (div_le_iff₀ hc).mp hch'
  have hjump : 0 ≤ jump := by
    have he : jump = (c * f d - d * f c) / (d * (c - d)) := by
      dsimp [jump, a, b]
      field_simp [ne_of_gt hd, ne_of_gt hcd]
      ring
    rw [he]
    exact div_nonneg (by nlinarith) (mul_pos hd hcd).le
  have hlo : ConcaveOn ℝ (Icc 0 d) f := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy α β hα hβ hαβ
    exact hconc.2 ⟨hx.1, hx.2.trans hdc.le⟩
      ⟨hy.1, hy.2.trans hdc.le⟩ hα hβ hαβ
  have hhi : ConcaveOn ℝ (Icc d c) f := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy α β hα hβ hαβ
    exact hconc.2 ⟨hd.le.trans hx.1, hx.2⟩
      ⟨hd.le.trans hy.1, hy.2⟩ hα hβ hαβ
  have hpoint (i : Fin n) : b * g i + jump * min (g i) d ≤ f (g i) := by
    by_cases h : g i ≤ d
    · have hch := Energy.Analytic.PolarEnvelope.concave_chord_lower hlo hd
        (show g i ∈ Icc 0 d from ⟨(hg i).1, h⟩) le_rfl le_rfl
      rw [hzero] at hch
      rw [min_eq_left h]
      have he : b * g i + jump * g i = (f d / d) * g i := by
        dsimp [jump, a]
        ring
      rw [he]
      simpa only [zero_add, sub_zero] using hch
    · have hdi : d ≤ g i := le_of_not_ge h
      have hch := Energy.Analytic.PolarEnvelope.concave_chord_lower hhi hdc
        (show g i ∈ Icc d c from ⟨hdi, (hg i).2⟩) le_rfl le_rfl
      rw [min_eq_right hdi]
      have he : b * g i + jump * d = f d + b * (g i - d) := by
        dsimp [jump, a]
        field_simp [ne_of_gt hd]
        ring
      rw [he]
      exact hch
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpoint i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs] at hsum
  have hmin := sum_min_lower g k hd.le hdc.le hg hs
  have hweighted := mul_le_mul_of_nonneg_left hmin hjump
  have he : (k : ℝ) * f c + f d =
      b * ((k : ℝ) * c + d) + jump * (((k + 1 : ℕ) : ℝ) * d) := by
    dsimp [b, jump, a]
    push_cast
    field_simp [ne_of_gt hd, ne_of_gt hcd]
    ring
  rw [he]
  linarith

theorem sin_cap_sum_lower {n : ℕ} (g : Fin n → ℝ) {c d : ℝ} (k : ℕ)
    (hd : 0 < d) (hdc : d < c) (hcpi : c ≤ Real.pi)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ c)
    (hs : ∑ i, g i = (k : ℝ) * c + d) :
    (k : ℝ) * Real.sin c + Real.sin d ≤ ∑ i, Real.sin (g i) := by
  have hconc : ConcaveOn ℝ (Icc 0 c) Real.sin := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy α β hα hβ hαβ
    exact DiskCovering.Geometry.Wheel.FiniteWheelArea.sin_concaveOn.2
      ⟨hx.1, hx.2.trans hcpi⟩ ⟨hy.1, hy.2.trans hcpi⟩ hα hβ hαβ
  exact concave_cap_sum_lower g k hconc Real.sin_zero hd hdc hg hs

end

theorem cap_sine_checked :
    Exact.Interval.RationalTrig.checkSinTurn gapCap (48403937 / 10^8) (48403938 / 10^8) = true := by
  native_decide

theorem remainder_sine_checked :
    Exact.Interval.RationalTrig.checkSinTurn (1 - 12 * gapCap)
      (21823434 / 10^8) (21823435 / 10^8) = true := by
  native_decide

noncomputable section

/-- Exact lower bound for an arbitrary finite turn-gap vector in the N23 cap.
No restriction to a particular number of anchors is needed. -/
theorem sineArea_lower {n : ℕ} (g : Fin n → ℝ)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ (gapCap : ℝ))
    (hs : ∑ i, g i = 1) :
    (areaLowerFloor : ℝ) < (1 / 2) * ∑ i, Real.sin (2 * Real.pi * g i) := by
  let c : ℝ := 2 * Real.pi * (gapCap : ℝ)
  let d : ℝ := 2 * Real.pi * (1 - 12 * (gapCap : ℝ))
  have hgap : (0 : ℝ) < (gapCap : ℝ) ∧
      12 * (gapCap : ℝ) < 1 ∧ 1 < 13 * (gapCap : ℝ) ∧ (gapCap : ℝ) < 1 / 2 := by
    norm_num [gapCap]
  rcases hgap with ⟨hgap0, h12, h13, hhalf⟩
  have hd : 0 < d := by
    dsimp [d]
    exact mul_pos (by positivity) (sub_pos.mpr h12)
  have hdc : d < c := by dsimp [d, c]; nlinarith [Real.pi_pos]
  have hcpi : c ≤ Real.pi := by dsimp [c]; nlinarith [Real.pi_pos]
  have hgr (i : Fin n) : 0 ≤ 2 * Real.pi * g i ∧ 2 * Real.pi * g i ≤ c := by
    constructor
    · exact mul_nonneg (by positivity) (hg i).1
    · exact mul_le_mul_of_nonneg_left (hg i).2 (by positivity)
  have hsr : (∑ i, 2 * Real.pi * g i) = (12 : ℝ) * c + d := by
    rw [← Finset.mul_sum, hs]
    dsimp [c, d]
    ring
  have hmin := sin_cap_sum_lower (fun i => 2 * Real.pi * g i) 12 hd hdc hcpi hgr hsr
  have hcap := (Exact.Interval.RationalTrig.sinTurnBounds_sound gapCap
    (48403937 / 10^8) (48403938 / 10^8) cap_sine_checked).1
  have hrem := (Exact.Interval.RationalTrig.sinTurnBounds_sound (1 - 12 * gapCap)
    (21823434 / 10^8) (21823435 / 10^8) remainder_sine_checked).1
  change ((48403937 / 10^8 : ℚ) : ℝ) ≤ Real.sin c at hcap
  have hrem' : ((21823434 / 10^8 : ℚ) : ℝ) ≤ Real.sin d := by
    simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_one, Rat.cast_ofNat] using hrem
  norm_num [areaLowerFloor] at hcap hrem' hmin ⊢
  linarith only [hmin, hcap, hrem']

/-- Public geometric binding: all anchors, angles and gaps remain those of
one physical cyclic configuration. -/
theorem area_lower {n : ℕ} (next : Fin n → Fin n)
    (q : Fin n → Point) (θ g : Fin n → ℝ)
    (hq : ∀ i, q i = (Real.cos (θ i), Real.sin (θ i)))
    (hangle : ∀ i, Real.sin (θ (next i) - θ i) = Real.sin (2 * Real.pi * g i))
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ (gapCap : ℝ))
    (hs : ∑ i, g i = 1) :
    (areaLowerFloor : ℝ) < Energy.Analytic.CircleAnchorArea.area next q := by
  rw [Energy.Analytic.CircleAnchorArea.area_eq_sin next θ (fun i => 2 * Real.pi * g i) q hq hangle]
  exact sineArea_lower g hg hs

end
end DiskCovering.N23.Lower.Geometry.AnchorArea

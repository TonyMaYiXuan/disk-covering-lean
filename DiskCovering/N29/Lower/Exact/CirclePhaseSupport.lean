module

public import DiskCovering.Exact.Interval.RationalTrig50

@[expose] public section

/-! A rational certificate for a supporting linear form on a closed interval
of turns. The bound is independent of how the physical angle interval was
obtained. -/

namespace DiskCovering.N29.Lower.Exact.CirclePhaseSupport

structure Phase where
  lo : ℚ
  hi : ℚ
  cosine : ℚ
  sine : ℚ
  cosError : ℚ
  sinError : ℚ
  cosWidth : ℚ
  deriving Inhabited, DecidableEq

def Phase.intercept (p : Phase) : ℚ := p.cosError + p.sinError - p.cosWidth

def supported (p : Phase) : Bool :=
  decide (0 ≤ p.lo ∧ p.lo ≤ p.hi ∧ p.hi ≤ 1) &&
    (DiskCovering.Exact.Interval.RationalTrig50.checkCosPi (p.lo + p.hi) ⟨p.cosine - p.cosError, p.cosine + p.cosError⟩ &&
     (DiskCovering.Exact.Interval.RationalTrig50.checkSinPi (p.lo + p.hi) ⟨p.sine - p.sinError, p.sine + p.sinError⟩ &&
      DiskCovering.Exact.Interval.RationalTrig50.checkCosPi (p.hi - p.lo) ⟨p.cosWidth, 2⟩))

theorem support (p : Phase) (ok : supported p = true) {v : ℝ}
    (a : (p.lo : ℝ) ≤ v) (b : v ≤ (p.hi : ℝ)) :
    -(p.cosine : ℝ) * Real.cos (2 * Real.pi * v) -
      (p.sine : ℝ) * Real.sin (2 * Real.pi * v) ≤ (p.intercept : ℝ) := by
  obtain ⟨range, middle⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨cs, last⟩ := Bool.and_eq_true_iff.mp middle
  obtain ⟨ss, ws⟩ := Bool.and_eq_true_iff.mp last
  obtain ⟨aa, _, bb⟩ := of_decide_eq_true range
  let m := Real.pi * ((p.lo : ℝ) + (p.hi : ℝ))
  let d := Real.pi * ((p.hi : ℝ) - (p.lo : ℝ))
  let t := 2 * Real.pi * v
  have C := DiskCovering.Exact.Interval.RationalTrig50.checkCosPi_sound cs
  have S := DiskCovering.Exact.Interval.RationalTrig50.checkSinPi_sound ss
  have W := (DiskCovering.Exact.Interval.RationalTrig50.checkCosPi_sound ws).1
  change ((p.cosine - p.cosError : ℚ) : ℝ) ≤ Real.cos _ ∧
    Real.cos _ ≤ ((p.cosine + p.cosError : ℚ) : ℝ) at C
  change ((p.sine - p.sinError : ℚ) : ℝ) ≤ Real.sin _ ∧
    Real.sin _ ≤ ((p.sine + p.sinError : ℚ) : ℝ) at S
  push_cast at C S W
  have error (u e z : ℝ) (lo : -e ≤ u) (hi : u ≤ e) (bounded : |z| ≤ 1) :
      u * z ≤ e := by
    calc
      u * z ≤ |u * z| := le_abs_self _
      _ = |u| * |z| := abs_mul _ _
      _ ≤ e * 1 := mul_le_mul (abs_le.mpr ⟨lo, hi⟩) bounded (abs_nonneg _) (by linarith only [lo, hi])
      _ = e := mul_one _
  have ec := error (Real.cos m - (p.cosine : ℝ)) p.cosError (Real.cos t)
    (by linarith only [C.1]) (by linarith only [C.2]) (Real.abs_cos_le_one _)
  have es := error (Real.sin m - (p.sine : ℝ)) p.sinError (Real.sin t)
    (by linarith only [S.1]) (by linarith only [S.2]) (Real.abs_sin_le_one _)
  have da : |t - m| ≤ d := by
    apply abs_le.mpr
    dsimp only [t, m, d]
    constructor <;>
      nlinarith only [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr a),
        mul_nonneg Real.pi_pos.le (sub_nonneg.mpr b)]
  have lo : (0 : ℝ) ≤ (p.lo : ℝ) := by exact_mod_cast aa
  have hi : (p.hi : ℝ) ≤ 1 := by exact_mod_cast bb
  have width : d ≤ Real.pi := by
    dsimp only [d]
    nlinarith only [mul_nonneg Real.pi_pos.le lo,
      mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hi)]
  have cmp := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (t - m)) width da
  rw [Real.cos_abs, Real.cos_sub] at cmp
  change (p.cosWidth : ℝ) ≤ Real.cos d at W
  change -(p.cosine : ℝ) * Real.cos t - (p.sine : ℝ) * Real.sin t ≤ _
  unfold Phase.intercept
  push_cast
  linarith only [cmp, W, ec, es]

end DiskCovering.N29.Lower.Exact.CirclePhaseSupport

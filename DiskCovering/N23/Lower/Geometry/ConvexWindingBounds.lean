module

public import DiskCovering.N23.Root.Constants
public import DiskCovering.N23.Lower.Geometry.ConvexWindingArea

@[expose] public section

/-! Fixed scalar bounds for the N23 responsibility-gap cap.  All five
trigonometric gates are exact rational checks at already specified
arguments; no sampled gap vector or numerical optimizer is used.  The
ordinary-area bound invokes the shared concave endpoint theorem, while
the fourteen-anchor chord-priced bound invokes finite Jensen. -/

namespace DiskCovering.N23.Lower.Geometry.ConvexWindingBounds
open Root (areaLowerFloor gapCap gapCap_pos)

open DiskCovering.N23.Lower.Geometry.ConvexWindingArea
open scoped BigOperators

def chordPrice : ℚ := 14 / 25
def lowerFloor : ℚ := 3425388 / 10^6

theorem cap_sine_checked :
    Exact.Interval.RationalTrig.checkSinTurn gapCap (48403937 / 10^8) (48403938 / 10^8) = true := by
  decide +kernel

theorem cap_cosine_checked :
    Exact.Interval.RationalTrig.checkCosTurn gapCap (7 / 8) 1 = true := by
  decide +kernel

theorem remainder_sine_checked :
    Exact.Interval.RationalTrig.checkSinTurn (1 - 12 * gapCap)
      (21823434 / 10^8) (21823435 / 10^8) = true := by
  decide +kernel

theorem mean_sine_checked :
    Exact.Interval.RationalTrig.checkSinTurn (1 / 14) (433883739117 / 10^12) 1 = true := by
  decide +kernel

theorem mean_cosine_checked :
    Exact.Interval.RationalTrig.checkCosTurn (1 / 14) 0 (900968867903 / 10^12) = true := by
  decide +kernel

noncomputable section

theorem cap_curvature :
    Real.sin (2 * Real.pi * (gapCap : ℝ)) ≤
      (chordPrice : ℝ) * Real.cos (2 * Real.pi * (gapCap : ℝ)) := by
  have hs := (Exact.Interval.RationalTrig.sinTurnBounds_sound gapCap
    (48403937 / 10^8) (48403938 / 10^8) cap_sine_checked).2
  have hc := (Exact.Interval.RationalTrig.cosTurnBounds_sound gapCap (7 / 8) 1 cap_cosine_checked).1
  norm_num [chordPrice] at hs hc ⊢
  linarith

theorem lowerFloor_lt_mean :
    (lowerFloor : ℝ) < (14 : ℝ) / 2 *
      (Real.sin (2 * Real.pi / 14) +
        (chordPrice : ℝ) * (1 - Real.cos (2 * Real.pi / 14))) := by
  have hs := (Exact.Interval.RationalTrig.sinTurnBounds_sound (1 / 14)
    (433883739117 / 10^12) 1 mean_sine_checked).1
  have hc := (Exact.Interval.RationalTrig.cosTurnBounds_sound (1 / 14)
    0 (900968867903 / 10^12) mean_cosine_checked).2
  have harg : 2 * Real.pi * ((1 / 14 : ℚ) : ℝ) = 2 * Real.pi / 14 := by
    norm_num; ring
  rw [harg] at hs hc
  norm_num [lowerFloor, chordPrice] at hs hc ⊢
  linarith

/-- Sharp enough ordinary-area lower bound for every N23 responsibility
ring, including both fourteen and fifteen anchors. -/
theorem sineArea_lower {b : ℕ} (g : Fin b → ℝ)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ (gapCap : ℝ)) (hs : ∑ i, g i = 1) :
    (areaLowerFloor : ℝ) < (1 / 2) * ∑ i, Real.sin (2 * Real.pi * g i) := by
  let cap : ℝ := 2 * Real.pi * (gapCap : ℝ)
  have hcap0 : 0 ≤ cap := mul_nonneg (by positivity) gapCap_pos.le
  have hcapPi : cap ≤ Real.pi := by
    dsimp [cap]
    have hh : (gapCap : ℝ) ≤ 1 / 2 := by norm_num [gapCap]
    nlinarith [Real.pi_pos]
  have hgR (i : Fin b) : 0 ≤ 2 * Real.pi * g i ∧ 2 * Real.pi * g i ≤ cap := by
    constructor
    · exact mul_nonneg (by positivity) (hg i).1
    · exact mul_le_mul_of_nonneg_left (hg i).2 (by positivity)
  have hsR : (∑ i, 2 * Real.pi * g i) = 2 * Real.pi := by
    rw [← Finset.mul_sum, hs, mul_one]
  have h12 : (12 : ℝ) * cap ≤ 2 * Real.pi := by
    have hh : 12 * (gapCap : ℝ) ≤ 1 := by norm_num [gapCap]
    dsimp [cap]
    nlinarith [Real.pi_pos]
  have h13 : 2 * Real.pi ≤ (13 : ℝ) * cap := by
    have hh : 1 ≤ 13 * (gapCap : ℝ) := by norm_num [gapCap]
    dsimp [cap]
    nlinarith [Real.pi_pos]
  have hl := Energy.Analytic.CircleAnchorArea.sineArea_lower_two_pi_concave
    (fun i => 2 * Real.pi * g i) 12 hcap0 hcapPi hgR hsR h12 h13
  have hsin := (Exact.Interval.RationalTrig.sinTurnBounds_sound gapCap
    (48403937 / 10^8) (48403938 / 10^8) cap_sine_checked).1
  have hrem := (Exact.Interval.RationalTrig.sinTurnBounds_sound (1 - 12 * gapCap)
    (21823434 / 10^8) (21823435 / 10^8) remainder_sine_checked).1
  have harg : 2 * Real.pi * ((1 - 12 * gapCap : ℚ) : ℝ) =
      2 * Real.pi - 12 * cap := by
    dsimp [cap]
    push_cast
    ring
  rw [harg] at hrem
  change ((48403937 / 10^8 : ℚ) : ℝ) ≤ Real.sin cap at hsin
  have hstrict : (areaLowerFloor : ℝ) <
      ((12 : ℝ) * Real.sin cap + Real.sin (2 * Real.pi - 12 * cap)) / 2 := by
    norm_num [areaLowerFloor] at hsin hrem ⊢
    linarith
  exact hstrict.trans_le hl

theorem area_lower {b : ℕ} (next : Fin b → Fin b)
    (q : Fin b → Point) (θ g : Fin b → ℝ)
    (hq : ∀ i, q i = (Real.cos (θ i), Real.sin (θ i)))
    (hsin : ∀ i, Real.sin (θ (next i) - θ i) = Real.sin (2 * Real.pi * g i))
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ (gapCap : ℝ)) (hs : ∑ i, g i = 1) :
    (areaLowerFloor : ℝ) < Energy.Analytic.CircleAnchorArea.area next q := by
  rw [Energy.Analytic.CircleAnchorArea.area_eq_sin next θ (fun i => 2 * Real.pi * g i) q hq hsin]
  exact sineArea_lower g hg hs

/-- The same fourteen physical anchors have augmented area greater than
`3.425388`; the squared-edge coefficient is exactly `7/50`. -/
theorem windingArea_lower (next : Fin 14 → Fin 14)
    (q : Fin 14 → Point) (θ g : Fin 14 → ℝ)
    (hq : ∀ i, q i = (Real.cos (θ i), Real.sin (θ i)))
    (hsin : ∀ i, Real.sin (θ (next i) - θ i) = Real.sin (2 * Real.pi * g i))
    (hcos : ∀ i, Real.cos (θ (next i) - θ i) = Real.cos (2 * Real.pi * g i))
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ (gapCap : ℝ)) (hs : ∑ i, g i = 1) :
    (lowerFloor : ℝ) < windingArea next (chordPrice : ℝ) q := by
  have hl := windingArea_lower_turns next (chordPrice : ℝ) q θ g
    (by norm_num : 0 < (14 : ℕ)) (by norm_num [chordPrice] : (0 : ℝ) ≤ chordPrice)
    (by norm_num [gapCap] : (gapCap : ℝ) ≤ 1 / 4) cap_curvature hq hsin hcos hg hs
  exact lowerFloor_lt_mean.trans_le hl

end
end DiskCovering.N23.Lower.Geometry.ConvexWindingBounds

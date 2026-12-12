module

public import DiskCovering.Energy.Analytic.AffineCosineEnvelope
public import DiskCovering.Exact.Interval.IntervalArithmetic

@[expose] public section

/-! Rational arithmetic for the affine cosine envelope. The checker below
contains no trigonometric or real operation. Its semantic theorem consumes
intervals proved by the shared Taylor checker. -/
namespace DiskCovering.N14.Lower.Energy.AffineCosineCertificate
open Exact.Interval

def valueBounds (co si cr R : Bounds) (code : ℚ) : Bounds :=
  subBounds
    (scaleBounds (mulBounds co (addBounds (pointBounds 1) cr)) (1/2))
    (mulBounds (mulBounds si
      (subBounds (pointBounds 1) (scaleBounds (nonnegativePowBounds R 2) (1/8))))
      (scaleBounds R code))

def errorUpper (co si cr R : Bounds) : ℚ :=
  absUpper co*((1-cr.lo)/2)+absUpper si*(R.hi^3/24+R.hi^5/120)

def vertexLower (a : ℚ) (co si cr R : Bounds) (code : ℚ) : ℚ :=
  (scaleBounds (valueBounds co si cr R code) (-a)).lo-
    |a| *errorUpper co si cr R

theorem value_contains {c r : ℝ} {co si cr R : Bounds}
    (hco : Contains co (Real.cos c)) (hsi : Contains si (Real.sin c))
    (hcr : Contains cr (Real.cos r)) (hR : Contains R r) (hR0 : 0 ≤ R.lo)
    (code : ℚ) :
    Contains (valueBounds co si cr R code)
      (DiskCovering.Energy.Analytic.AffineCosineEnvelope.value c r (r*(code : ℝ))) := by
  have hpow := nonnegativePowBounds_contains hR0 hR 2
  have hleft := scaleBounds_contains
    (mulBounds_contains hco (addBounds_contains (pointBounds_contains 1) hcr)) (1/2)
  have hright := mulBounds_contains
    (mulBounds_contains hsi
      (subBounds_contains (pointBounds_contains 1) (scaleBounds_contains hpow (1/8))))
    (scaleBounds_contains hR code)
  convert subBounds_contains hleft hright using 1 <;>
    norm_num [valueBounds,DiskCovering.Energy.Analytic.AffineCosineEnvelope.value]; ring

theorem error_le {c r : ℝ} {co si cr R : Bounds}
    (hco : Contains co (Real.cos c)) (hsi : Contains si (Real.sin c))
    (hcr : Contains cr (Real.cos r)) (hR : Contains R r) (hR0 : 0 ≤ R.lo) :
    DiskCovering.Energy.Analytic.AffineCosineEnvelope.error c r ≤ (errorUpper co si cr R : ℝ) := by
  have h0 : (0:ℝ) ≤ r := le_trans (by exact_mod_cast hR0) hR.1
  have hU : (0:ℝ) ≤ R.hi := h0.trans hR.2
  have hco0 : (0:ℝ) ≤ absUpper co := by exact_mod_cast absUpper_nonneg co
  have hsi0 : (0:ℝ) ≤ absUpper si := by exact_mod_cast absUpper_nonneg si
  have hc0 : (0:ℝ) ≤ (1-Real.cos r)/2 := by linarith [Real.cos_le_one r]
  have hc1 : (1-Real.cos r)/2 ≤ (1-(cr.lo : ℝ))/2 := by linarith [hcr.1]
  have hp : r^3/24+r^5/120 ≤ (R.hi : ℝ)^3/24+(R.hi : ℝ)^5/120 := by
    gcongr <;> exact hR.2
  have h1 := mul_le_mul (absUpper_sound hco) hc1 hc0 hco0
  have h2 := mul_le_mul (absUpper_sound hsi) hp (by positivity) hsi0
  unfold DiskCovering.Energy.Analytic.AffineCosineEnvelope.error errorUpper
  push_cast
  exact add_le_add h1 h2

theorem vertexLower_sound (a code : ℚ) {c r : ℝ} {co si cr R : Bounds}
    (hco : Contains co (Real.cos c)) (hsi : Contains si (Real.sin c))
    (hcr : Contains cr (Real.cos r)) (hR : Contains R r) (hR0 : 0 ≤ R.lo) :
    (vertexLower a co si cr R code : ℝ) ≤
      -(a : ℝ)*DiskCovering.Energy.Analytic.AffineCosineEnvelope.value c r (r*(code : ℝ))-
        |(a : ℝ)| *DiskCovering.Energy.Analytic.AffineCosineEnvelope.error c r := by
  have hv := (scaleBounds_contains (value_contains hco hsi hcr hR hR0 code) (-a)).1
  have he := mul_le_mul_of_nonneg_left (error_le hco hsi hcr hR hR0) (abs_nonneg (a : ℝ))
  unfold vertexLower
  push_cast
  push_cast at hv
  nlinarith only [hv,he]

end DiskCovering.N14.Lower.Energy.AffineCosineCertificate

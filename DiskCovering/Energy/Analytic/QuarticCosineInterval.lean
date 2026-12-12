module

public import DiskCovering.Energy.Simplex.QuarticSimplex
public import DiskCovering.Exact.Interval.IntervalArithmetic
public import Mathlib.Tactic

@[expose] public section

/-! Rational enclosures of the common quartic cosine polynomial and its
uniform remainder from interval bounds at the expansion center. -/

namespace DiskCovering.Energy.Analytic.QuarticCosineInterval
open Exact.Interval
open scoped Matrix

def polynomialBox (cosine sine : Bounds) (R : ℚ) : Fin 5 → Bounds := ![
  scaleBounds cosine (1-R^6/23040),
  scaleBounds (negBounds sine) (1-R^4/384),
  scaleBounds cosine (-1/2+R^4/1280),
  scaleBounds (negBounds sine) (-1/6+R^2/96),
  scaleBounds cosine (1/24-R^2/480)]

def errorUpper (cosine sine : Bounds) (R : ℚ) : ℚ :=
  absUpper cosine*R^6/23040 +
    absUpper sine*(R^5/1920+R^7/5040) + R^8/40320

theorem polynomialBox_contains {cosine sine : Bounds} {center : ℝ}
    (hc : Contains cosine (Real.cos center)) (hs : Contains sine (Real.sin center))
    (R : ℚ) (k : Fin 5) : Contains (polynomialBox cosine sine R k)
      (Simplex.QuarticSimplex.cosineCoefficients center (R : ℝ) k) := by
  fin_cases k
  · have h := scaleBounds_contains hc (1-R^6/23040)
    push_cast at h
    simpa [polynomialBox, Simplex.QuarticSimplex.cosineCoefficients] using h
  · have h := scaleBounds_contains (negBounds_contains hs) (1-R^4/384)
    push_cast at h
    simpa [polynomialBox, Simplex.QuarticSimplex.cosineCoefficients] using h
  · have h := scaleBounds_contains hc (-1/2+R^4/1280)
    push_cast at h
    simpa [polynomialBox, Simplex.QuarticSimplex.cosineCoefficients] using h
  · have h := scaleBounds_contains (negBounds_contains hs) (-1/6+R^2/96)
    push_cast at h
    simpa [polynomialBox, Simplex.QuarticSimplex.cosineCoefficients] using h
  · have h := scaleBounds_contains hc (1/24-R^2/480)
    push_cast at h
    simpa [polynomialBox, Simplex.QuarticSimplex.cosineCoefficients] using h

theorem errorUpper_sound {cosine sine : Bounds} {center : ℝ}
    (hc : Contains cosine (Real.cos center)) (hs : Contains sine (Real.sin center))
    {R : ℚ} (hR : 0 ≤ R) : DiskCovering.Energy.Analytic.TrigonometricQuartic.error center (R : ℝ) ≤
      (errorUpper cosine sine R : ℝ) := by
  have hcos := absUpper_sound hc
  have hsin := absUpper_sound hs
  have hr : 0 ≤ (R : ℝ) := by exact_mod_cast hR
  unfold DiskCovering.Energy.Analytic.TrigonometricQuartic.error errorUpper
  push_cast
  gcongr

end DiskCovering.Energy.Analytic.QuarticCosineInterval

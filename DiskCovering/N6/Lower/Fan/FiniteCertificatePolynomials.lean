module

public import DiskCovering.N6.Lower.Fan.FiniteCertificateAngles
public import DiskCovering.N6.Lower.Energy.QuarticSimplexPermutation

@[expose] public section

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace DiskCovering.N6.Lower.Fan.FiniteCertificate
open scoped BigOperators Matrix
open DiskCovering.Interval FiniteIntervals FourierData

noncomputable section

theorem polynomialBox_contains (m : Mode) (k : Fin 5) :
    Contains (polynomialBox m k) (QuarticSimplex.cosineCoefficients (center m) (R m) k) :=
  QuarticCosineInterval.polynomialBox_contains (cosineBox_contains m) (sineBox_contains m) (R m) k

theorem scaledPolynomialBox_contains (m : Mode) (k : Fin 5) :
    Contains (scaledPolynomialBox m k)
      (QuarticSimplex.cosineCoefficients (center m) (R m) k / (Nat.choose 4 k.val : ℝ) *
        ((6*(cap : ℝ)-2*Real.pi)/6)^k.val) := by
  have hc := scaleBounds_contains (polynomialBox_contains m k) ((Nat.choose 4 k.val : ℚ)⁻¹)
  have hs := nonnegativePowBounds_contains (by decide +kernel : 0 ≤ phaseScaleBox.lo)
    phaseScaleBox_contains k.val
  simpa only [scaledPolynomialBox, Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv] using
    mulBounds_contains hc hs

theorem polarInputs_contains (m : Mode) (u : Tuple) :
    Contains ((polarInputs m).eval u)
      (QuarticSimplex.cosinePolar (vertex m) (center m) (R m) u) := by
  unfold QuarticSimplex.cosinePolar
  rw [funext (vertex_scaled_integer m), QuarticSimplex.polar_scaled_integer]
  apply sumBox_contains
  intro k _
  simpa only [polarInputs, Vector.getElem_ofFn, Rat.cast_intCast] using
    scaleBounds_contains (scaledPolynomialBox_contains m k)
      (QuarticSimplex.integerElementary (fun j => phaseNumerator m (u j)) k)

theorem polarBounds_contains (m : Mode) (t : Tuple) :
    Contains (polarBounds m t) (QuarticSimplex.cosinePolar (vertex m) (center m) (R m) t) := by
  have h := polarInputs_contains m (sortTuple t)
  simpa only [polarBounds, QuarticSimplex.cosinePolar, sortTuple,
    QuarticSimplex.polar_comp_perm] using h

theorem errorUpper_sound (m : Mode) :
    TrigonometricQuartic.error (center m) (R m) ≤ (errorUpper m : ℝ) :=
  QuarticCosineInterval.errorUpper_sound (cosineBox_contains m) (sineBox_contains m) (R_nonneg m)

theorem errorUpper_nonneg (m : Mode) : 0 ≤ errorUpper m := by
  unfold errorUpper QuarticCosineInterval.errorUpper
  have hr := R_nonneg m
  have hc := absUpper_nonneg (cosineBox m)
  have hs := absUpper_nonneg (sineBox m)
  positivity

end
end DiskCovering.N6.Lower.Fan.FiniteCertificate

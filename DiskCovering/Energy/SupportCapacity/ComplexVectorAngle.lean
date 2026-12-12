module

public import DiskCovering.Geometry.Basic.AngleIncrement
public import DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
public import DiskCovering.Geometry.Basic.SignedAngle

@[expose] public section

/-!
The principal argument and the coordinate-vector angle are the same
geometric angle.  This bridge keeps the actual endpoints: a winding equation
for their complex ratios gives an inequality for those very edge capacities.
-/

namespace DiskCovering.Energy.SupportCapacity.AngleIncrement
open Geometry.Basic.AngleIncrement (pointComplex pointComplex_norm signedIncrement)
open Geometry.Basic (cross dot length)

open scoped BigOperators
noncomputable section

theorem pointComplex_ne_zero_of_length_pos {p : Point} (hp : 0 < length p) :
    pointComplex p ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [pointComplex_norm]
  exact hp.ne'

theorem cos_signedIncrement {p q : Point}
    (hp : 0 < length p) (hq : 0 < length q) :
    Real.cos (signedIncrement p q) = dot p q / (length p * length q) := by
  rw [signedIncrement, Complex.cos_arg
    (div_ne_zero (pointComplex_ne_zero_of_length_pos hq)
      (pointComplex_ne_zero_of_length_pos hp)),
    norm_div, pointComplex_norm, pointComplex_norm, Complex.div_re,
    Complex.normSq_eq_norm_sq, pointComplex_norm]
  simp only [pointComplex, dot]
  field_simp [hp.ne', hq.ne']

theorem abs_signedIncrement {p q : Point}
    (hp : 0 < length p) (hq : 0 < length q) :
    |signedIncrement p q| = Geometry.Basic.VectorAngle.angle p q := by
  unfold Geometry.Basic.VectorAngle.angle
  rw [← cos_signedIncrement hp hq, ← Real.cos_abs (signedIncrement p q)]
  exact (Real.arccos_cos (abs_nonneg _)
    (Complex.abs_arg_le_pi (pointComplex q / pointComplex p))).symm

theorem signedIncrement_le_angle {p q : Point}
    (hp : 0 < length p) (hq : 0 < length q) :
    signedIncrement p q ≤ Geometry.Basic.VectorAngle.angle p q := by
  rw [← abs_signedIncrement hp hq]
  exact le_abs_self _

theorem signed_value_eq_increment {p q : Point}
    (hp : 0 < length p) (hq : 0 < length q) :
    Geometry.Basic.SignedAngle.value p q = signedIncrement p q := by
  have him : (pointComplex q / pointComplex p).im = cross p q / length p ^ 2 := by
    rw [Complex.div_im, Complex.normSq_eq_norm_sq, pointComplex_norm]
    simp only [pointComplex, cross]
    ring
  have hden : 0 < length p ^ 2 := sq_pos_of_pos hp
  by_cases hc : 0 ≤ cross p q
  · have hi : 0 ≤ (pointComplex q / pointComplex p).im := by
      rw [him]
      exact div_nonneg hc hden.le
    have ha : 0 ≤ signedIncrement p q := Complex.arg_nonneg_iff.mpr hi
    rw [Geometry.Basic.SignedAngle.value, ite_eq_left hc, ← abs_signedIncrement hp hq, abs_of_nonneg ha]
  · have hi : (pointComplex q / pointComplex p).im < 0 := by
      rw [him]
      exact div_neg_of_neg_of_pos (lt_of_not_ge hc) hden
    have ha : signedIncrement p q < 0 := Complex.arg_neg_iff.mpr hi
    rw [Geometry.Basic.SignedAngle.value, ite_eq_right hc, ← abs_signedIncrement hp hq, abs_of_neg ha, neg_neg]

theorem second_endpoint_phase {p q : Point} {a : ℝ}
    (hp : 0 < length p) (hq : 0 < length q)
    (hrep : p = Geometry.Wheel.PolarChordDistance.polarPoint (length p) a) :
    q = Geometry.Wheel.PolarChordDistance.polarPoint (length q) (a + signedIncrement p q) := by
  rw [← signed_value_eq_increment hp hq]
  exact Geometry.Basic.SignedAngle.second_endpoint_phase hp hrep

/-- Positive integral winding forces total unoriented edge capacity at
least one, even before any convexity or star-shapedness has been proved. -/
theorem one_le_sum_view_of_winding {ι : Type*} [Fintype ι]
    (next : ι → ι) (p : ι → Point) (w : ℕ) (hw : 0 < w)
    (hp : ∀ i, 0 < length (p i))
    (hturn : (∑ i, signedIncrement (p i) (p (next i))) =
      2 * Real.pi * (w : ℝ)) :
    1 ≤ ∑ i, DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.viewShare (p i) (p (next i)) := by
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => signedIncrement_le_angle (hp i) (hp (next i)))
  rw [hturn] at hsum
  have hwN : 1 ≤ w := hw
  have hwR : (1 : ℝ) ≤ w := by exact_mod_cast hwN
  have hpi : 0 < 2 * Real.pi := by positivity
  have hmul := mul_le_mul_of_nonneg_left hwR hpi.le
  have htotal : 2 * Real.pi ≤ ∑ i, Geometry.Basic.VectorAngle.angle (p i) (p (next i)) := by
    linarith
  simp only [DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.viewShare, ← Finset.sum_div]
  exact (le_div_iff₀ hpi).mpr (by simpa using htotal)


end
end DiskCovering.Energy.SupportCapacity.AngleIncrement

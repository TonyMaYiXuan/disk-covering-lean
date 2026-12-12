module

public import DiskCovering.Geometry.Wheel.PolarChordDistance
public import DiskCovering.Geometry.Wheel.TwoDiskFiveCycle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-!
A local geometric source for the directional cap in the
eight-point obstruction. It starts with actual Euclidean squared distances
and polar-coordinate equalities. The principal-angle representative is an
explicit input; choosing compatible representatives around the entire circle
remains a global transport task.
-/

namespace DiskCovering.Geometry.Radial.BoundaryDirectionCap
open DiskCovering.Geometry.Basic (sqDist_eq)

open Wheel.PolarChordDistance
noncomputable section

private theorem cos_abs (x : ℝ) : Real.cos |x| = Real.cos x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, Real.cos_neg]

/-- A point within distance 2*r<1 from a unit-circle point has a positive
radial dot product with that boundary point. -/
theorem cos_pos_of_close_boundary {p q : Point} {R u v eta r : ℝ}
    (hp : p = polarPoint R u) (hq : q = polarPoint 1 v)
    (hcos : Real.cos eta = Real.cos (v-u))
    (hR : 0 ≤ R) (hr0 : 0 ≤ r) (hrhalf : r < 1/2)
    (hdist : sqDist p q ≤ 4 * r ^ 2) : 0 < Real.cos eta := by
  have hid : sqDist p q = R ^ 2 + 1 - 2 * R * Real.cos eta := by
    rw [hp, hq, sqDist_eq, sqNorm_polarPoint, sqNorm_polarPoint, dot_polarPoint, ← hcos]
    ring
  by_contra! hbad
  have hprod := mul_nonpos_of_nonneg_of_nonpos hR hbad
  have hrsmall : 4 * r ^ 2 < 1 := by
    have h := mul_pos (show 0 < 1-2*r by linarith) (show 0 < 1+2*r by linarith)
    nlinarith [h]
  nlinarith [hid, hdist, hprod, sq_nonneg R, hrsmall]

/-- Actual distance and a principal angular lift give the sharp cap asin(2*r).
No inverse-cosine radius formula or approximate trigonometric bound is used. -/
theorem angle_abs_le_arcsin_two_mul {p q : Point} {R u v eta r : ℝ}
    (hp : p = polarPoint R u) (hq : q = polarPoint 1 v)
    (hcos : Real.cos eta = Real.cos (v-u))
    (hR : 0 ≤ R) (hr0 : 0 ≤ r) (hrhalf : r < 1/2)
    (heta : eta ∈ Set.Icc (-Real.pi) Real.pi)
    (hdist : sqDist p q ≤ 4 * r ^ 2) : |eta| ≤ Real.arcsin (2*r) := by
  have hcpos := cos_pos_of_close_boundary hp hq hcos hR hr0 hrhalf hdist
  have hepi : |eta| ≤ Real.pi := _root_.abs_le.mpr heta
  have hehalf : |eta| ≤ Real.pi/2 := by
    by_contra! hbad
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi
      (by linarith [Real.pi_pos] : (0 : ℝ) ≤ Real.pi/2) hepi hbad
    rw [Real.cos_pi_div_two, cos_abs] at hlt
    linarith
  have hsin0 : 0 ≤ Real.sin |eta| :=
    Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg eta) hepi
  have hid : sqDist p q =
      (R - Real.cos |eta|) ^ 2 + (Real.sin |eta|) ^ 2 := by
    rw [hp, hq, sqDist_eq, sqNorm_polarPoint, sqNorm_polarPoint, dot_polarPoint, ← hcos]
    rw [← cos_abs eta]
    nlinarith [Real.sin_sq_add_cos_sq |eta|]
  have hsinsq : (Real.sin |eta|) ^ 2 ≤ 4 * r ^ 2 := by
    nlinarith [hid, hdist, sq_nonneg (R - Real.cos |eta|)]
  have hsin : Real.sin |eta| ≤ 2*r := by
    by_contra! hbad
    have hprod := mul_pos (sub_pos.mpr hbad)
      (show 0 < Real.sin |eta| + 2*r by linarith)
    nlinarith [hprod, hsinsq]
  have heDom : |eta| ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) :=
    ⟨by linarith [abs_nonneg eta, Real.pi_pos], hehalf⟩
  have hrDom : 2*r ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  exact (Real.le_arcsin_iff_sin_le heDom hrDom).2 hsin

/-- The local directional premise can be discharged by a real covering disk
containing both p and q. This is the use at a common small-circle boundary point. -/
theorem angle_abs_le_of_same_disk {p q c : Point} {R u v eta r : ℝ}
    (hp : p = polarPoint R u) (hq : q = polarPoint 1 v)
    (hcos : Real.cos eta = Real.cos (v-u))
    (hR : 0 ≤ R) (hr0 : 0 ≤ r) (hrhalf : r < 1/2)
    (heta : eta ∈ Set.Icc (-Real.pi) Real.pi)
    (hpc : sqDist p c ≤ r ^ 2) (hqc : sqDist q c ≤ r ^ 2) :
    |eta| ≤ Real.arcsin (2*r) :=
  angle_abs_le_arcsin_two_mul hp hq hcos hR hr0 hrhalf heta
    (Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hpc hqc)

end
end DiskCovering.Geometry.Radial.BoundaryDirectionCap

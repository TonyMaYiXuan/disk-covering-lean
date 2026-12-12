module

public import DiskCovering.N16.Lower.Classification.SmallCycleWinding
public import DiskCovering.N16.Lower.Classification.Geometry

@[expose] public section

/-! Real principal-angle cancellation for actual short-rod triangles. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (dot length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqDist_eq sqNorm sqNorm_nonneg vsub)

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model

private theorem point_ne_zero_of_short_rod {x b : Point} {r : ℝ}
    (hb : r^2 < sqNorm b) (hx : sqDist x b ≤ r^2) : x ≠ (0,0) := by
  intro hzero
  have heq : sqDist (0,0) b = sqNorm b := by dsimp [sqDist, sqNorm]; ring
  rw [hzero, heq] at hx
  linarith

private theorem arg_relative_to_short_rod {x b : Point} {r : ℝ}
    (hb : r^2 < sqNorm b) (hx : sqDist x b ≤ r^2) :
    |Complex.arg (pointComplex x / pointComplex b)| < Real.pi/2 := by
  have hbpos : 0 < sqNorm b := lt_of_le_of_lt (sq_nonneg r) hb
  have hdot : 0 < dot x b := by
    have hid := sqDist_eq x b
    have hxpos := sqNorm_nonneg x
    nlinarith
  have hnorm : Complex.normSq (pointComplex b) = sqNorm b := by
    dsimp [Complex.normSq, pointComplex, sqNorm]
    ring
  have hre : 0 < (pointComplex x / pointComplex b).re := by
    rw [Complex.div_re, ← add_div]
    change 0 < (x.1*b.1 + x.2*b.2) / Complex.normSq (pointComplex b)
    rw [hnorm]
    exact div_pos hdot hbpos
  exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)

/-- If two points lie in the same closed ball that misses the origin, their
principal signed increment telescopes through its center. -/
theorem signedIncrement_common_disk {x y b : Point} {r : ℝ}
    (hb : r^2 < sqNorm b) (hx : sqDist x b ≤ r^2) (hy : sqDist y b ≤ r^2) :
    signedIncrement x y = Complex.arg (pointComplex y / pointComplex b) -
      Complex.arg (pointComplex x / pointComplex b) := by
  have hxne := pointComplex_ne_zero_winding (point_ne_zero_of_short_rod hb hx)
  have hyne := pointComplex_ne_zero_winding (point_ne_zero_of_short_rod hb hy)
  have hbne : pointComplex b ≠ 0 := by
    apply pointComplex_ne_zero_winding
    intro hzero
    rw [hzero] at hb
    norm_num [sqNorm] at hb
    nlinarith [sq_nonneg r]
  have hxb := arg_relative_to_short_rod hb hx
  have hyb := arg_relative_to_short_rod hb hy
  have hrange : Complex.arg (pointComplex y / pointComplex b) -
      Complex.arg (pointComplex x / pointComplex b) ∈ Set.Ioc (-Real.pi) Real.pi := by
    have hx' := abs_lt.mp hxb
    have hy' := abs_lt.mp hyb
    constructor <;> linarith [Real.pi_pos]
  have hco : (Complex.arg (pointComplex y / pointComplex x) : Real.Angle) =
      ((Complex.arg (pointComplex y / pointComplex b) -
        Complex.arg (pointComplex x / pointComplex b) : ℝ) : Real.Angle) := by
    rw [Complex.arg_div_coe_angle hyne hxne, Real.Angle.coe_sub,
      Complex.arg_div_coe_angle hyne hbne, Complex.arg_div_coe_angle hxne hbne]
    abel
  have he := (Complex.arg_coe_angle_eq_iff_eq_toReal).mp hco
  rw [Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hrange] at he
  exact he

/-- Any triangle contained in one such ball has zero signed angle sum. -/
theorem triangle_signedIncrement_zero {x y z b : Point} {r : ℝ}
    (hb : r^2 < sqNorm b) (hx : sqDist x b ≤ r^2)
    (hy : sqDist y b ≤ r^2) (hz : sqDist z b ≤ r^2) :
    signedIncrement x y + signedIncrement y z + signedIncrement z x = 0 := by
  rw [signedIncrement_common_disk hb hx hy,
    signedIncrement_common_disk hb hy hz,
    signedIncrement_common_disk hb hz hx]
  ring

/-- The center of a disk covering a unit-circle point lies farther than its
radius from the origin when twice the radius is below one. -/
theorem boundary_owner_far_from_origin {q b : Point} {r : ℝ}
    (hq : sqNorm q = 1) (hr : 0 ≤ r) (hsmall : 2*r < 1)
    (hqb : length (vsub q b) ≤ r) : r^2 < sqNorm b := by
  have hqnorm : length q = 1 := by
    have hs := length_sq q
    have hn := length_nonneg q
    rw [hq] at hs
    nlinarith
  have htriangle := length_vsub_triangle q b (0,0)
  have hlen : length q ≤ length (vsub q b) + length b := by
    simpa [vsub] using htriangle
  have hb : r < length b := by linarith
  have hsq := length_sq b
  nlinarith [sq_nonneg (length b-r)]

/-- A face witness joined by two radius rods to a unit-circle point is
farther than the radius from the origin when three radii fit below one. -/
theorem boundary_supported_witness_far {q b p : Point} {r : ℝ}
    (hq : sqNorm q = 1) (hr : 0 ≤ r) (hsmall : 3*r < 1)
    (hqb : length (vsub q b) ≤ r) (hpb : length (vsub p b) ≤ r) :
    r^2 < sqNorm p := by
  have hqnorm : length q = 1 := by
    have hs := length_sq q
    have hn := length_nonneg q
    rw [hq] at hs
    nlinarith
  have hfirst := length_vsub_triangle q b (0,0)
  have hsecond := length_vsub_triangle b p (0,0)
  have hfirst' : length q ≤ length (vsub q b) + length b := by simpa [vsub] using hfirst
  have hsecond' : length b ≤ length (vsub p b) + length p := by
    calc
      length b ≤ length (vsub b p) + length p := by simpa [vsub] using hsecond
      _ = length (vsub p b) + length p := by rw [length_vsub_swap]
  have hp : r < length p := by linarith
  have hsq := length_sq p
  nlinarith [sq_nonneg (length p-r)]

end DiskCovering.N16.Lower.Classification

module

public import DiskCovering.Energy.SupportCapacity.ComplexVectorAngle
public import DiskCovering.Geometry.Circle.CircleIntersection
public import DiskCovering.Geometry.Basic.Rotation
public import DiskCovering.Geometry.Rod.Triangulation

@[expose] public section

/-! Exact signed-angle transport under the actual origin-preserving
similarities used to choose a polar frame.  A reflection together with
reversal of both endpoints preserves the signed principal increment,
including its branch convention. -/

namespace DiskCovering.PolarFrame

noncomputable section

def reflect (reverse : Bool) (p : Point) : Point := if reverse then mirror p else p

theorem reflect_sqNorm (reverse : Bool) (p : Point) :
    sqNorm (reflect reverse p) = sqNorm p := by
  cases reverse <;> simp [reflect, sqNorm_mirror]

theorem reflect_sqDist (reverse : Bool) (p q : Point) :
    sqDist (reflect reverse p) (reflect reverse q) = sqDist p q := by
  cases reverse <;> simp [reflect, sqDist_mirror]

theorem reflect_length (reverse : Bool) (p : Point) :
    length (reflect reverse p) = length p := by simp only [length, reflect_sqNorm]

theorem rotation_length (r : Rotation) (p : Point) : length (r.apply p) = length p := by
  simp only [length, r.sqNorm_apply]

theorem rotation_orient (r : Rotation) (p q v : Point) :
    orient (r.apply p) (r.apply q) (r.apply v) = orient p q v := by
  have hd (a b : Point) : vsub (r.apply a) (r.apply b) = r.apply (vsub a b) := by
    apply Prod.ext <;> dsimp [vsub, Rotation.apply] <;> ring
  simp only [orient, hd, SignedAngle.rotation_cross]

theorem increment_scale {a : ℝ} (ha : a ≠ 0) (p q : Point) :
    AngleIncrement.signedIncrement (vsmul a p) (vsmul a q) =
      AngleIncrement.signedIncrement p q := by
  have hc (v : Point) : AngleIncrement.pointComplex (vsmul a v) =
      (a : ℂ) * AngleIncrement.pointComplex v := by
    apply Complex.ext <;> simp [AngleIncrement.pointComplex, vsmul]
  have hca : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  unfold AngleIncrement.signedIncrement
  rw [hc, hc, mul_div_mul_left _ _ hca]

theorem increment_rotation (r : Rotation) {p q : Point}
    (hp : 0 < length p) (hq : 0 < length q) :
    AngleIncrement.signedIncrement (r.apply p) (r.apply q) =
      AngleIncrement.signedIncrement p q := by
  rw [← AngleIncrement.signed_value_eq_increment
    (by simpa only [rotation_length] using hp)
    (by simpa only [rotation_length] using hq),
    SignedAngle.rotation_value, AngleIncrement.signed_value_eq_increment hp hq]

theorem increment_mirror_swap {p q : Point}
    (hp : 0 < length p) (hq : 0 < length q) :
    AngleIncrement.signedIncrement (mirror q) (mirror p) =
      AngleIncrement.signedIncrement p q := by
  have hlen (v : Point) : length (mirror v) = length v := by simp only [length, sqNorm_mirror]
  have hdot : dot (mirror q) (mirror p) = dot p q := by unfold mirror dot; ring
  have hcross : cross (mirror q) (mirror p) = cross p q := by unfold mirror cross; ring
  have hangle : VectorAngle.angle (mirror q) (mirror p) = VectorAngle.angle p q := by
    simp only [VectorAngle.angle, hdot, hlen, mul_comm (length q) (length p)]
  rw [← AngleIncrement.signed_value_eq_increment
      (by simpa only [hlen] using hq) (by simpa only [hlen] using hp),
    ← AngleIncrement.signed_value_eq_increment hp hq]
  simp only [SignedAngle.value, hcross, hangle]

theorem normalize_rod {r : ℝ} (hr : 0 < r) {p q : Point}
    (hrod : sqDist p q ≤ r ^ 2) :
    sqDist (vsmul (1 / r) p) (vsmul (1 / r) q) ≤ 1 := by
  rw [sqDist_scale]
  calc
    _ ≤ (1 / r) ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_left hrod (sq_nonneg _)
    _ = 1 := by field_simp [hr.ne']

theorem normalize_distance {r : ℝ} (hr : 0 < r) (p q : Point) :
    sqDist (vsmul (1 / r) p) (vsmul (1 / r) q) = sqDist p q / r ^ 2 := by
  rw [sqDist_scale]
  field_simp [hr.ne']


end
end DiskCovering.PolarFrame

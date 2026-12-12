module

public import DiskCovering.Geometry.Basic.CoverStability

@[expose] public section

/-!
# Two witnesses in the same lens

All distances below are the Euclidean `sqDist`/`length` distances of this
project, rather than the product metric on `Point = ℝ × ℝ`.

The four-point identity retains the same two centres and the same two
witnesses.  In particular it is applicable when one witness is a boundary
responsibility switch and the other is a Voronoi-face witness.  No choice of
new centres or new witnesses is made in this module.
-/

namespace DiskCovering.Geometry.Circle.CommonLens
open DiskCovering.Geometry.Basic (dot length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle sqNorm sqNorm_nonneg vsub)

/-- The nonnegative remainder that is lost in the usual lens diameter bound. -/
def remainder (o o' q w : Point) : Point :=
  (o.1 + o'.1 - q.1 - w.1, o.2 + o'.2 - q.2 - w.2)

/-- A Euclidean four-point identity, in the original coordinates. -/
theorem four_point_identity (o o' q w : Point) :
    sqDist q o + sqDist q o' + sqDist w o + sqDist w o' =
      sqDist o o' + sqDist q w + sqNorm (remainder o o' q w) := by
  dsimp [sqDist, sqNorm, remainder]
  ring

/-- The full joint bound, including the nonnegative remainder. -/
theorem joint_sq_with_remainder {ρ : ℝ} {o o' q w : Point}
    (hqo : sqDist q o ≤ ρ ^ 2) (hqo' : sqDist q o' ≤ ρ ^ 2)
    (hwo : sqDist w o ≤ ρ ^ 2) (hwo' : sqDist w o' ≤ ρ ^ 2) :
    sqDist o o' + sqDist q w + sqNorm (remainder o o' q w) ≤ 4 * ρ ^ 2 := by
  rw [← four_point_identity]
  linarith

/-- Two points in the same two radius-`ρ` disks cannot vary independently. -/
theorem joint_sq {ρ : ℝ} {o o' q w : Point}
    (hqo : sqDist q o ≤ ρ ^ 2) (hqo' : sqDist q o' ≤ ρ ^ 2)
    (hwo : sqDist w o ≤ ρ ^ 2) (hwo' : sqDist w o' ≤ ρ ^ 2) :
    sqDist o o' + sqDist q w ≤ 4 * ρ ^ 2 := by
  have h := joint_sq_with_remainder hqo hqo' hwo hwo'
  have hn := sqNorm_nonneg (remainder o o' q w)
  linarith

/-- Equal distances to the same two centres put the two witnesses on the
same perpendicular bisector.  This equality keeps the actual direction of
the outer edge, which a scalar lens-diameter estimate forgets. -/
theorem common_bisector {o o' q w : Point}
    (hq : sqDist q o = sqDist q o') (hw : sqDist w o = sqDist w o') :
    dot (vsub o' o) (vsub q w) = 0 := by
  dsimp [sqDist] at hq hw
  dsimp [dot, vsub]
  nlinarith

/-- A supporting plane for a squared Euclidean norm.  There is no unit
direction condition and no sampled angular domain. -/
theorem quadratic_support (a x : Point) :
    2 * dot a x ≤ sqNorm x + sqNorm a := by
  have h := sqNorm_nonneg (vsub x a)
  dsimp [sqNorm, dot, vsub] at *
  nlinarith

/-- Rational choices of `a,b,c` give small exact linear rows for a finite
checker.  The tangent is global in all four physical points; it is not a
restriction to a neighborhood of the tangent point. -/
theorem joint_supporting_plane {ρ : ℝ} {o o' q w : Point}
    (hqo : sqDist q o ≤ ρ ^ 2) (hqo' : sqDist q o' ≤ ρ ^ 2)
    (hwo : sqDist w o ≤ ρ ^ 2) (hwo' : sqDist w o' ≤ ρ ^ 2)
    (a b c : Point) :
    2 * dot a (vsub o o') + 2 * dot b (vsub q w) +
      2 * dot c (remainder o o' q w) ≤
      4 * ρ ^ 2 + sqNorm a + sqNorm b + sqNorm c := by
  have ha := quadratic_support a (vsub o o')
  have hb := quadratic_support b (vsub q w)
  have hc := quadratic_support c (remainder o o' q w)
  have hj := joint_sq_with_remainder hqo hqo' hwo hwo'
  change 2 * dot a (vsub o o') ≤ sqDist o o' + sqNorm a at ha
  change 2 * dot b (vsub q w) ≤ sqDist q w + sqNorm b at hb
  linarith

/-- Equal distances at the actual face witness also retain its power
relation to the actual switch.  This is extra directional information
when the switch is nearest to `o` among all the original sites. -/
theorem face_power_identity {o q w v : Point}
    (hw : sqDist w o = sqDist w v) :
    sqDist q v - sqDist q o = 2 * dot (vsub q w) (vsub o v) := by
  dsimp [sqDist] at hw
  dsimp [sqDist, dot, vsub]
  nlinarith

private theorem length_vsub_sq (a b : Point) :
    length (vsub a b) ^ 2 = sqDist a b := by
  rw [length_sq]
  rfl

/-- If `v` is within `ρ` of the second witness, the positive excess of its
distance from the first witness is at most the distance between witnesses. -/
theorem excess_le_witness_distance {ρ : ℝ} {q w v : Point} (hρ : 0 ≤ ρ)
    (hwv : sqDist w v ≤ ρ ^ 2) :
    max 0 (length (vsub q v) - ρ) ≤ length (vsub q w) := by
  have hwv' : length (vsub w v) ≤ ρ :=
    length_le_of_sq_le hρ (by simpa [sqNorm, vsub, sqDist] using hwv)
  exact max_le (length_nonneg _) (by
    have ht := length_vsub_triangle q w v
    linarith)

/-- The phase-sensitive joint outer-edge/shallow-point inequality. -/
theorem edge_sq_add_excess_sq {ρ : ℝ} {o o' q w v : Point} (hρ : 0 ≤ ρ)
    (hqo : sqDist q o ≤ ρ ^ 2) (hqo' : sqDist q o' ≤ ρ ^ 2)
    (hwo : sqDist w o ≤ ρ ^ 2) (hwo' : sqDist w o' ≤ ρ ^ 2)
    (hwv : sqDist w v ≤ ρ ^ 2) :
    sqDist o o' + max 0 (length (vsub q v) - ρ) ^ 2 ≤ 4 * ρ ^ 2 := by
  have he := excess_le_witness_distance (q := q) hρ hwv
  have he0 : 0 ≤ max 0 (length (vsub q v) - ρ) := le_max_left _ _
  have hw0 := length_nonneg (vsub q w)
  have hs := joint_sq hqo hqo' hwo hwo'
  have hws := length_vsub_sq q w
  nlinarith

/-- Retaining the four-point remainder strengthens the excess inequality. -/
theorem edge_sq_add_excess_sq_with_remainder {ρ : ℝ} {o o' q w v : Point}
    (hρ : 0 ≤ ρ)
    (hqo : sqDist q o ≤ ρ ^ 2) (hqo' : sqDist q o' ≤ ρ ^ 2)
    (hwo : sqDist w o ≤ ρ ^ 2) (hwo' : sqDist w o' ≤ ρ ^ 2)
    (hwv : sqDist w v ≤ ρ ^ 2) :
    sqDist o o' + max 0 (length (vsub q v) - ρ) ^ 2 +
      sqNorm (remainder o o' q w) ≤ 4 * ρ ^ 2 := by
  have he := excess_le_witness_distance (q := q) hρ hwv
  have he0 : 0 ≤ max 0 (length (vsub q v) - ρ) := le_max_left _ _
  have hw0 := length_nonneg (vsub q w)
  have hs := joint_sq_with_remainder hqo hqo' hwo hwo'
  have hws := length_vsub_sq q w
  nlinarith

end DiskCovering.Geometry.Circle.CommonLens

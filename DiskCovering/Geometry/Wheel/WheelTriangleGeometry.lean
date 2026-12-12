module

public import DiskCovering.Geometry.Wheel.WheelAnchor

@[expose] public section

/-!

Finite geometric semantics for the wheel area reduction: actual triangle
determinants, the shared-edge equal-area fact, and orthogonal coordinates
adapted to actual circular-arc endpoints. No Voronoi extraction or measure
decomposition is asserted by this module.

-/

namespace DiskCovering.Geometry.Wheel.WheelTriangleGeometry
open DiskCovering.Geometry.Basic (cross dot length length_le_of_sq_le length_nonneg length_sq sqNorm vadd vsmul vsub)

open DiskCovering.Geometry.Wheel.WheelAreaCalculus DiskCovering.Geometry.Wheel.WheelPriceSupport DiskCovering.Geometry.Wheel.WheelAnchor
noncomputable section

def triangleArea (center p q : Point) : ℝ :=
  |cross (vsub p center) (vsub q center)| / 2

def signedTriangleArea (center p q : Point) : ℝ :=
  cross (vsub p center) (vsub q center) / 2

theorem signedTriangleArea_le (center p q : Point) :
    signedTriangleArea center p q ≤ triangleArea center p q := by
  unfold signedTriangleArea triangleArea
  have h := le_abs_self (cross (vsub p center) (vsub q center))
  linarith

theorem neg_signedTriangleArea_le (center p q : Point) :
    -signedTriangleArea center p q ≤ triangleArea center p q := by
  unfold signedTriangleArea triangleArea
  have h := neg_le_abs (cross (vsub p center) (vsub q center))
  linarith

theorem cross_sq_add_dot_sq (p q : Point) :
    (cross p q) ^ 2 + (dot p q) ^ 2 = sqNorm p * sqNorm q := by
  unfold cross dot sqNorm
  ring

theorem triangleArea_eq_of_gram {center p q : Point} {alpha : ℝ}
    (ha0 : 0 ≤ alpha) (hapi : alpha ≤ Real.pi)
    (hGram : dot (vsub p center) (vsub q center) =
      length (vsub p center) * length (vsub q center) * Real.cos alpha) :
    triangleArea center p q = length (vsub p center) *
      length (vsub q center) * Real.sin alpha / 2 := by
  let a := length (vsub p center)
  let b := length (vsub q center)
  have ha : 0 ≤ a := length_nonneg _
  have hb : 0 ≤ b := length_nonneg _
  have hs : 0 ≤ Real.sin alpha := Real.sin_nonneg_of_nonneg_of_le_pi ha0 hapi
  have hdet := cross_sq_add_dot_sq (vsub p center) (vsub q center)
  rw [← length_sq (vsub p center), ← length_sq (vsub q center), hGram] at hdet
  have hscaled := congrArg (fun x : ℝ => (a * b) ^ 2 * x)
    (Real.sin_sq_add_cos_sq alpha)
  have hsq : (cross (vsub p center) (vsub q center)) ^ 2 =
      (a * b * Real.sin alpha) ^ 2 := by
    change (cross (vsub p center) (vsub q center)) ^ 2 +
      (a * b * Real.cos alpha) ^ 2 = a ^ 2 * b ^ 2 at hdet
    nlinarith [hdet, hscaled]
  have hsqAbs : |cross (vsub p center) (vsub q center)| ^ 2 =
      (a * b * Real.sin alpha) ^ 2 := by simpa only [sq_abs] using hsq
  have hprod0 : 0 ≤ a * b * Real.sin alpha := by positivity
  have habs : |cross (vsub p center) (vsub q center)| = a * b * Real.sin alpha := by
    nlinarith [hsqAbs, abs_nonneg (cross (vsub p center) (vsub q center))]
  unfold triangleArea
  rw [habs]

theorem triangleArea_le_of_radius {center p q : Point} {alpha r : ℝ}
    (hr0 : 0 ≤ r) (ha0 : 0 ≤ alpha) (hapi : alpha ≤ Real.pi)
    (hp : sqDist p center ≤ r ^ 2) (hq : sqDist q center ≤ r ^ 2)
    (hGram : dot (vsub p center) (vsub q center) =
      length (vsub p center) * length (vsub q center) * Real.cos alpha) :
    triangleArea center p q ≤ r ^ 2 * Real.sin alpha / 2 := by
  have hap : length (vsub p center) ≤ r := length_le_of_sq_le hr0 hp
  have haq : length (vsub q center) ≤ r := length_le_of_sq_le hr0 hq
  have hprod : length (vsub p center) * length (vsub q center) ≤ r ^ 2 := by
    calc
      _ ≤ r * length (vsub q center) :=
        mul_le_mul_of_nonneg_right hap (length_nonneg _)
      _ ≤ r * r := mul_le_mul_of_nonneg_left haq hr0
      _ = _ := by ring
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi ha0 hapi
  have h := mul_le_mul_of_nonneg_right hprod hs
  rw [triangleArea_eq_of_gram ha0 hapi hGram]
  linarith

theorem triangleArea_lt_of_strict_radius {center p q : Point} {alpha r : ℝ}
    (hr0 : 0 < r) (ha0 : 0 < alpha) (hapi : alpha < Real.pi)
    (hp : sqDist p center < r ^ 2) (hq : sqDist q center ≤ r ^ 2)
    (hGram : dot (vsub p center) (vsub q center) =
      length (vsub p center) * length (vsub q center) * Real.cos alpha) :
    triangleArea center p q < r ^ 2 * Real.sin alpha / 2 := by
  have hap : length (vsub p center) < r := by
    have hs := length_sq (vsub p center)
    change length (vsub p center) ^ 2 = sqDist p center at hs
    nlinarith [hs, length_nonneg (vsub p center)]
  have haq : length (vsub q center) ≤ r := length_le_of_sq_le hr0.le hq
  have hprod : length (vsub p center) * length (vsub q center) < r ^ 2 := by
    by_cases hzero : length (vsub q center) = 0
    · rw [hzero, mul_zero]
      positivity
    · have hpos : 0 < length (vsub q center) :=
        lt_of_le_of_ne (length_nonneg _) (Ne.symm hzero)
      calc
        _ < r * length (vsub q center) := mul_lt_mul_of_pos_right hap hpos
        _ ≤ r * r := mul_le_mul_of_nonneg_left haq hr0.le
        _ = _ := by ring
  have hs := Real.sin_pos_of_pos_of_lt_pi ha0 hapi
  have h := mul_lt_mul_of_pos_right hprod hs
  rw [triangleArea_eq_of_gram ha0.le hapi.le hGram]
  linarith

/-- The two actual triangles adjacent to a Voronoi side have equal area.
Only the two endpoint equidistance identities are required. -/
theorem triangleArea_eq_of_shared_equidistance {c d p q : Point}
    (hp : sqDist p c = sqDist p d) (hq : sqDist q c = sqDist q d) :
    triangleArea c p q = triangleArea d p q := by
  have hpc : sqNorm (vsub p c) = sqNorm (vsub p d) := hp
  have hqc : sqNorm (vsub q c) = sqNorm (vsub q d) := hq
  have hid (a : Point) : sqNorm (vsub p a) + sqNorm (vsub q a) -
      2 * dot (vsub p a) (vsub q a) = sqDist p q := by
    unfold sqNorm vsub dot sqDist
    ring
  have hdot : dot (vsub p c) (vsub q c) = dot (vsub p d) (vsub q d) := by
    have hc := hid c
    have hd := hid d
    rw [hpc, hqc] at hc
    linarith
  have hc := cross_sq_add_dot_sq (vsub p c) (vsub q c)
  have hd := cross_sq_add_dot_sq (vsub p d) (vsub q d)
  rw [hpc, hqc, hdot] at hc
  have hsq : (cross (vsub p c) (vsub q c)) ^ 2 =
      (cross (vsub p d) (vsub q d)) ^ 2 := by linarith
  have hsqAbs : |cross (vsub p c) (vsub q c)| ^ 2 =
      |cross (vsub p d) (vsub q d)| ^ 2 := by simpa only [sq_abs] using hsq
  have habs : |cross (vsub p c) (vsub q c)| = |cross (vsub p d) (vsub q d)| := by
    nlinarith [hsqAbs, abs_nonneg (cross (vsub p c) (vsub q c)),
      abs_nonneg (cross (vsub p d) (vsub q d))]
  unfold triangleArea
  rw [habs]

def quarterTurn (e : Point) : Point := (-e.2, e.1)

def frame (e p : Point) : Point := (dot p e, cross e p)

def arcPlus (e : Point) (u : ℝ) : Point :=
  vadd (vsmul (Real.cos u) e) (vsmul (Real.sin u) (quarterTurn e))

def arcMinus (e : Point) (u : ℝ) : Point :=
  vsub (vsmul (Real.cos u) e) (vsmul (Real.sin u) (quarterTurn e))

theorem frame_sub (e p q : Point) : frame e (vsub p q) = vsub (frame e p) (frame e q) := by
  apply Prod.ext <;> dsimp [frame, vsub, dot, cross] <;> ring

theorem frame_sqNorm {e : Point} (he : sqNorm e = 1) (p : Point) :
    sqNorm (frame e p) = sqNorm p := by
  calc
    _ = sqNorm e * sqNorm p := by unfold frame sqNorm dot cross; ring
    _ = _ := by rw [he, one_mul]

theorem frame_sqDist {e : Point} (he : sqNorm e = 1) (p q : Point) :
    sqDist (frame e p) (frame e q) = sqDist p q := by
  change sqNorm (vsub (frame e p) (frame e q)) = sqNorm (vsub p q)
  rw [← frame_sub, frame_sqNorm he]

theorem frame_dot {e : Point} (he : sqNorm e = 1) (p q : Point) :
    dot (frame e p) (frame e q) = dot p q := by
  calc
    _ = sqNorm e * dot p q := by unfold frame sqNorm dot cross; ring
    _ = _ := by rw [he, one_mul]

theorem frame_length {e : Point} (he : sqNorm e = 1) (p : Point) :
    length (frame e p) = length p := by unfold length; rw [frame_sqNorm he]

theorem frame_arcPlus {e : Point} (he : sqNorm e = 1) (u : ℝ) :
    frame e (arcPlus e u) = (Real.cos u, Real.sin u) := by
  have hx : (frame e (arcPlus e u)).1 = Real.cos u * sqNorm e := by
    unfold frame arcPlus vadd vsmul quarterTurn dot sqNorm
    dsimp
    ring
  have hy : (frame e (arcPlus e u)).2 = Real.sin u * sqNorm e := by
    unfold frame arcPlus vadd vsmul quarterTurn cross sqNorm
    dsimp
    ring
  apply Prod.ext <;> dsimp
  · simpa [he] using hx
  · simpa [he] using hy

theorem frame_arcMinus {e : Point} (he : sqNorm e = 1) (u : ℝ) :
    frame e (arcMinus e u) = (Real.cos u, -Real.sin u) := by
  have hx : (frame e (arcMinus e u)).1 = Real.cos u * sqNorm e := by
    unfold frame arcMinus vsub vsmul quarterTurn dot sqNorm
    dsimp
    ring
  have hy : (frame e (arcMinus e u)).2 = -Real.sin u * sqNorm e := by
    unfold frame arcMinus vsub vsmul quarterTurn cross sqNorm
    dsimp
    ring
  apply Prod.ext <;> dsimp
  · simpa [he] using hx
  · simpa [he] using hy

def arcContribution (e : Point) (u : ℝ) (center : Point) : ℝ :=
  u - Real.sin u * dot center e

/-- Clockwise boundary orientation, with explicit signs for the four straight
triangles. The residual terms telescope around the finite cycle. This is a
coordinate polynomial identity and needs no measure or triangulation theorem. -/
theorem signed_cell_identity {o center p p' q q' e : Point} {u : ℝ}
    (hq : q = arcPlus e u) (hq' : q' = arcMinus e u) :
    -signedTriangleArea o p p' + signedTriangleArea center p p' -
      signedTriangleArea center p q + signedTriangleArea center p' q' +
      arcContribution e u center =
    u + (cross o p' - cross o p + cross p' q' - cross p q) / 2 := by
  rw [hq, hq']
  unfold signedTriangleArea arcContribution arcPlus arcMinus
    vsub vadd vsmul quarterTurn dot cross
  ring

/-- The support inequality in arbitrary actual coordinates. The frame is
explicitly tied to both endpoints; no independent replacement points occur. -/
theorem arcContribution_le_regular_support {r t alpha u : ℝ} {e center p q : Point}
    (hrlo : (789 : ℝ) / 2000 ≤ r) (hrhalf : r < 1 / 2)
    (ht0 : 0 ≤ t) (hthi : t ≤ Real.pi / 6)
    (hroot : r * (1 + 2 * Real.cos (2 * t)) = 1)
    (ha0 : 0 ≤ alpha) (hapi : alpha ≤ Real.pi)
    (hu0 : 0 ≤ u) (huhalf : u ≤ Real.pi / 2)
    (he : sqNorm e = 1) (hpArc : p = arcPlus e u) (hqArc : q = arcMinus e u)
    (hnorm : sqNorm center ≤ 1 - r ^ 2)
    (hp : sqDist p center ≤ r ^ 2) (hq : sqDist q center ≤ r ^ 2)
    (hGram : dot (vsub p center) (vsub q center) =
      length (vsub p center) * length (vsub q center) * Real.cos alpha) :
    arcContribution e u center ≤ curvedSector r (6 * t) +
      priceLambda r * (alpha - 6 * t) + priceMu r * (u - t) := by
  have hpFrame : frame e p = (Real.cos u, Real.sin u) := by
    rw [hpArc, frame_arcPlus he]
  have hqFrame : frame e q = (Real.cos u, -Real.sin u) := by
    rw [hqArc, frame_arcMinus he]
  have hp' : sqDist (Real.cos u, Real.sin u) (frame e center) ≤ r ^ 2 := by
    rw [← hpFrame, frame_sqDist he]
    exact hp
  have hq' : sqDist (Real.cos u, -Real.sin u) (frame e center) ≤ r ^ 2 := by
    rw [← hqFrame, frame_sqDist he]
    exact hq
  have hnorm' : sqNorm (frame e center) ≤ 1 - r ^ 2 := by
    rw [frame_sqNorm he]
    exact hnorm
  have hGram' : dot (vsub (Real.cos u, Real.sin u) (frame e center))
        (vsub (Real.cos u, -Real.sin u) (frame e center)) =
      length (vsub (Real.cos u, Real.sin u) (frame e center)) *
        length (vsub (Real.cos u, -Real.sin u) (frame e center)) * Real.cos alpha := by
    rw [← hpFrame, ← hqFrame, ← frame_sub, ← frame_sub,
      frame_dot he, frame_length he, frame_length he]
    exact hGram
  exact DiskCovering.Geometry.Wheel.WheelAnchor.arcContribution_le_regular_support hrlo hrhalf ht0 hthi hroot
    ha0 hapi hu0 huhalf hnorm' hp' hq' hGram'

end
end DiskCovering.Geometry.Wheel.WheelTriangleGeometry

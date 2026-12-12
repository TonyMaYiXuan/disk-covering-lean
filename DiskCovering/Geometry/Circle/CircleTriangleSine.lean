module

public import DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
public import DiskCovering.Geometry.Basic.VectorAngle
public import DiskCovering.Geometry.Wheel.TwoDiskViewCalculus

@[expose] public section

/-!
The actual circle equalities behind the touching-footprint
part of the two-disk argument. All three points p,A,B must lie on the same
radius-r circle. Containment of A or B in its interior is deliberately not an
accepted substitute; that stronger assertion is mathematically false.

The radius/determinant identity is a coordinate polynomial identity. It yields
the sine law for the genuine view angle and hence the inverse-sine lower bound.
-/

namespace DiskCovering.Geometry.Circle.CircleTriangleSine
open DiskCovering.Geometry.Basic (cross dot length length_nonneg length_sq sqDist_pos sqNorm vsub)

open Wheel.PolarChordDistance Wheel.RelativeBoundaryAngle Wheel.TwoDiskViewCalculus
noncomputable section

theorem adjugate_gram_identity (c a b : Point) :
    sqNorm c * (cross a b)^2 =
      sqNorm b * (dot c a)^2 + sqNorm a * (dot c b)^2 -
        2 * dot a b * dot c a * dot c b := by
  unfold sqNorm cross dot
  ring

/-- Three actual equal distances, rather than a supplied circumradius claim. -/
theorem circle_radius_identity {p A B c : Point} {r : ℝ}
    (hp : sqDist p c = r^2) (hA : sqDist A c = r^2) (hB : sqDist B c = r^2) :
    4*r^2 * (cross (vsub A p) (vsub B p))^2 =
      sqDist A p * sqDist B p * sqDist A B := by
  let u := vsub A p
  let v := vsub B p
  let w := vsub c p
  have hw : sqNorm w = r^2 := by
    have hid : sqNorm w = sqDist p c := by unfold w sqNorm vsub sqDist; ring
    rw [hid, hp]
  have hu : dot w u = sqNorm u / 2 := by
    have hid : sqDist A c-sqDist p c = sqNorm u-2*dot w u := by
      unfold u w sqDist sqNorm dot vsub
      ring
    rw [hA, hp] at hid
    linarith
  have hv : dot w v = sqNorm v / 2 := by
    have hid : sqDist B c-sqDist p c = sqNorm v-2*dot w v := by
      unfold v w sqDist sqNorm dot vsub
      ring
    rw [hB, hp] at hid
    linarith
  have hd : sqDist A B = sqNorm u+sqNorm v-2*dot u v := by
    unfold u v sqDist sqNorm dot vsub
    ring
  have hgram := adjugate_gram_identity w u v
  rw [hw, hu, hv] at hgram
  have hscaled := congrArg (fun z : ℝ => sqNorm u*sqNorm v*z) hd
  change 4*r^2*(cross u v)^2 = sqNorm u*sqNorm v*sqDist A B
  nlinarith [hgram, hscaled]

/-- The sine law attached to the same actual vectors. Either acute or obtuse
view angles are allowed; only their true nonnegative sine is used. -/
theorem chord_eq_two_radius_sine {p A B c : Point} {r alpha : ℝ}
    (hr0 : 0 ≤ r)
    (hp : sqDist p c = r^2) (hA : sqDist A c = r^2) (hB : sqDist B c = r^2)
    (hPA : 0 < length (vsub A p)) (hPB : 0 < length (vsub B p))
    (halpha : alpha ∈ Set.Icc (0 : ℝ) Real.pi)
    (hview : cross (vsub A p) (vsub B p) =
      length (vsub A p)*length (vsub B p)*Real.sin alpha) :
    length (vsub A B) = 2*r*Real.sin alpha := by
  let X := length (vsub A p)
  let Y := length (vsub B p)
  let Z := length (vsub A B)
  have hX : sqDist A p = X^2 := (length_sq (vsub A p)).symm
  have hY : sqDist B p = Y^2 := (length_sq (vsub B p)).symm
  have hZ : sqDist A B = Z^2 := (length_sq (vsub A B)).symm
  have hrad := circle_radius_identity hp hA hB
  rw [hview, hX, hY, hZ] at hrad
  have hfactor : (X*Y)^2 * ((2*r*Real.sin alpha)^2-Z^2) = 0 := by
    nlinarith [hrad]
  have hXY : (X*Y)^2 ≠ 0 := by
    have hpos : 0 < (X*Y)^2 := by dsimp [X,Y]; positivity
    exact ne_of_gt hpos
  have hsq : (2*r*Real.sin alpha)^2-Z^2 = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left hXY
  have hs : 0 ≤ Real.sin alpha := Real.sin_nonneg_of_nonneg_of_le_pi halpha.1 halpha.2
  have hz : 0 ≤ Z := length_nonneg _
  have hprod : 0 ≤ 2*r*Real.sin alpha := by positivity
  change Z = 2*r*Real.sin alpha
  nlinarith [hsq, hz, hprod]

theorem unit_chord_length {Q x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi) :
    length (vsub (unitPoint Q) (unitPoint (Q+x))) = 2*Real.sin (x/2) := by
  have hdist := sqDist_polar_halfangle
    (p := unitPoint Q) (q := unitPoint (Q+x))
    (R := 1) (S := 1) (u := Q) (v := Q+x) (eta := x) rfl rfl
    (by congr 1; ring)
  norm_num at hdist
  have hlen := length_sq (vsub (unitPoint Q) (unitPoint (Q+x)))
  have hnonneg := length_nonneg (vsub (unitPoint Q) (unitPoint (Q+x)))
  have hs : 0 ≤ Real.sin (x/2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  change length (vsub (unitPoint Q) (unitPoint (Q+x)))^2 =
    sqDist (unitPoint Q) (unitPoint (Q+x)) at hlen
  nlinarith [hdist, hlen, hnonneg, hs]

theorem length_to_unit_pos {p A : Point} (hp : sqNorm p < 1) (hA : sqNorm A = 1) :
    0 < length (vsub A p) := by
  have hne : A ≠ p := by intro h; rw [h] at hA; linarith
  exact Real.sqrt_pos.2 (sqDist_pos hne)

/-- The mathematically valid local view-angle lower bound. The endpoints are
actual points on BOTH the unit circle and the small circle. -/
theorem view_le_of_circle_endpoints {p c : Point} {Q x r alpha : ℝ}
    (hr0 : 0 < r) (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi)
    (hpunit : sqNorm p < 1)
    (hp : sqDist p c = r^2)
    (hA : sqDist (unitPoint Q) c = r^2)
    (hB : sqDist (unitPoint (Q+x)) c = r^2)
    (halpha : alpha ∈ Set.Icc (0 : ℝ) Real.pi)
    (hview : cross (vsub (unitPoint Q) p) (vsub (unitPoint (Q+x)) p) =
      length (vsub (unitPoint Q) p)*length (vsub (unitPoint (Q+x)) p)*Real.sin alpha) :
    view r x ≤ alpha := by
  have hPA := length_to_unit_pos hpunit (unitPoint_sqNorm Q)
  have hPB := length_to_unit_pos hpunit (unitPoint_sqNorm (Q+x))
  have hlaw := chord_eq_two_radius_sine hr0.le hp hA hB hPA hPB halpha hview
  rw [unit_chord_length hx0 hxpi] at hlaw
  have hs : Real.sin alpha = Real.sin (x/2)/r := by
    apply (eq_div_iff (ne_of_gt hr0)).2
    nlinarith [hlaw]
  by_cases haHalf : alpha ≤ Real.pi/2
  · unfold view
    rw [← hs, Real.arcsin_sin (by linarith [halpha.1, Real.pi_pos]) haHalf]
  · exact (Real.arcsin_le_pi_div_two _).trans (lt_of_not_ge haHalf).le

/-- Version whose view angle is constructed from the actual endpoint
vectors. The only orientation premise is the true signed determinant. -/
theorem actual_view_le_of_circle_endpoints {p c : Point} {Q x r : ℝ}
    (hr0 : 0 < r) (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi)
    (hpunit : sqNorm p < 1)
    (hp : sqDist p c = r^2)
    (hA : sqDist (unitPoint Q) c = r^2)
    (hB : sqDist (unitPoint (Q+x)) c = r^2)
    (hcross : 0 ≤ cross (vsub (unitPoint Q) p) (vsub (unitPoint (Q+x)) p)) :
    view r x ≤ Basic.VectorAngle.angle
      (vsub (unitPoint Q) p) (vsub (unitPoint (Q+x)) p) :=
  view_le_of_circle_endpoints hr0 hx0 hxpi hpunit hp hA hB
    (Basic.VectorAngle.angle_mem_Icc _ _) (Basic.VectorAngle.cross_eq_of_nonneg hcross)

end
end DiskCovering.Geometry.Circle.CircleTriangleSine

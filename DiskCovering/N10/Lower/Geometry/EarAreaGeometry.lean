module

public import DiskCovering.Geometry.Wheel.WheelTriangleGeometry
public import DiskCovering.Geometry.Basic.PentagonArea
public import DiskCovering.Geometry.Wheel.DirectArcArea

@[expose] public section

/-!
Actual-point geometry for a wheel with deleted boundary ears. A gap polygon
is the signed shoelace expression for R,c,p,d,L. Its absolute value is bounded
by the existing rational pentagon certificate for an ear, or by two genuine
triangle areas for a zero gap. No polygon simplicity or measure premise is
used. The signed chain identity below is the complete local cancellation
needed to recover pi from the boundary half-arcs.
-/

namespace DiskCovering.N10.Lower.Geometry.EarAreaGeometry
open DiskCovering.Geometry.Basic (cross dot sqNorm vadd vsmul vsub)

open DiskCovering.Geometry.Wheel.WheelTriangleGeometry
noncomputable section

theorem sqDist_reverse (p q : Point) : sqDist p q = sqDist q p := by
  unfold sqDist
  ring

/-- An angle-free bound for an actual triangle with two short sides. -/
theorem triangleArea_le_half_square {c p q : Point} {r : ℝ}
    (hp : sqDist p c ≤ r ^ 2) (hq : sqDist q c ≤ r ^ 2) :
    triangleArea c p q ≤ r ^ 2 / 2 := by
  let u := vsub p c
  let v := vsub q c
  have habs : |cross u v| ≤ (sqNorm u + sqNorm v) / 2 := by
    apply abs_le.mpr
    constructor
    · have h1 := sq_nonneg (u.1 + v.2)
      have h2 := sq_nonneg (u.2 - v.1)
      unfold cross sqNorm
      nlinarith
    · have h1 := sq_nonneg (u.1 - v.2)
      have h2 := sq_nonneg (u.2 + v.1)
      unfold cross sqNorm
      nlinarith
  change sqNorm u ≤ r ^ 2 at hp
  change sqNorm v ≤ r ^ 2 at hq
  change |cross u v| / 2 ≤ r ^ 2 / 2
  linarith

theorem abs_signedTriangleArea (c p q : Point) :
    |signedTriangleArea c p q| = triangleArea c p q := by
  unfold signedTriangleArea triangleArea
  rw [abs_div]
  norm_num

/-- A zero-gap five-point chain is exactly two signed triangles. -/
theorem zero_gap_polygon_identity (R c p d : Point) :
    DiskCovering.Geometry.Basic.PentagonArea.signedArea R c p d R =
      signedTriangleArea c p R + signedTriangleArea d R p := by
  unfold DiskCovering.Geometry.Basic.PentagonArea.signedArea signedTriangleArea vsub cross
  ring

theorem zero_gap_polygon_le {R c p d : Point} {r : ℝ}
    (hp : sqDist p c ≤ r ^ 2) (hR : sqDist R c ≤ r ^ 2)
    (hpd : sqDist p d ≤ r ^ 2) (hRd : sqDist R d ≤ r ^ 2) :
    |DiskCovering.Geometry.Basic.PentagonArea.signedArea R c p d R| ≤ r ^ 2 := by
  rw [zero_gap_polygon_identity]
  have ha := abs_add_le (signedTriangleArea c p R) (signedTriangleArea d R p)
  rw [abs_signedTriangleArea, abs_signedTriangleArea] at ha
  have hc := triangleArea_le_half_square hp hR
  have hd := triangleArea_le_half_square hRd hpd
  linarith

theorem sine_le_radius {r u : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hu : u ∈ Set.Icc (0 : ℝ) (Real.arcsin r)) :
    0 ≤ Real.sin u ∧ Real.sin u ≤ r := by
  have hhalf := Real.arcsin_le_pi_div_two r
  have hs0 := Real.sin_nonneg_of_nonneg_of_le_pi hu.1
    (by linarith [hu.2, Real.pi_pos])
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos, hu.1] : -(Real.pi / 2) ≤ u) hhalf hu.2
  rw [Real.sin_arcsin (by linarith : -1 ≤ r) hr1] at hs
  exact ⟨hs0, hs⟩

/-- Both gap endpoints are the actual points represented by the same unit
midline and half-angle; their distance is the usual chord length. -/
theorem arc_chord_sq {e : Point} (he : sqNorm e = 1) (u : ℝ) :
    sqDist (arcMinus e u) (arcPlus e u) = 4 * (Real.sin u) ^ 2 := by
  calc
    _ = 4 * (Real.sin u) ^ 2 * sqNorm e := by
      unfold sqDist arcMinus arcPlus vsub vadd vsmul quarterTurn sqNorm
      ring
    _ = _ := by rw [he, mul_one]

theorem arc_chord_sq_le {e : Point} {r u : ℝ}
    (he : sqNorm e = 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hu : u ∈ Set.Icc (0 : ℝ) (Real.arcsin r)) :
    sqDist (arcMinus e u) (arcPlus e u) ≤ 4 * r ^ 2 := by
  obtain ⟨hs0, hs⟩ := sine_le_radius hr0 hr1 hu
  rw [arc_chord_sq he]
  nlinarith

theorem arcContribution_le_arcArea {e c L R : Point} {r u : ℝ}
    (he : sqNorm e = 1) (hs : 0 ≤ Real.sin u)
    (hL : L = arcPlus e u) (hR : R = arcMinus e u)
    (hp : sqDist L c ≤ r ^ 2) (hm : sqDist R c ≤ r ^ 2) :
    DiskCovering.Geometry.Wheel.WheelTriangleGeometry.arcContribution e u c ≤ DiskCovering.Geometry.Wheel.DirectArcArea.arcArea r u := by
  have hLframe : frame e L = (Real.cos u, Real.sin u) := by
    rw [hL, frame_arcPlus he]
  have hRframe : frame e R = (Real.cos u, -Real.sin u) := by
    rw [hR, frame_arcMinus he]
  have hp' : sqDist (Real.cos u, Real.sin u) (frame e c) ≤ r ^ 2 := by
    rw [← hLframe, frame_sqDist he]
    exact hp
  have hm' : sqDist (Real.cos u, -Real.sin u) (frame e c) ≤ r ^ 2 := by
    rw [← hRframe, frame_sqDist he]
    exact hm
  exact DiskCovering.Geometry.Wheel.DirectArcArea.arcContribution_le hs hp' hm'

theorem own_arc_cross_identity {e c L R : Point} {u : ℝ}
    (hL : L = arcPlus e u) (hR : R = arcMinus e u) :
    DiskCovering.Geometry.Wheel.WheelTriangleGeometry.arcContribution e u c =
      u + (cross c R - cross c L) / 2 := by
  rw [hL, hR]
  unfold DiskCovering.Geometry.Wheel.WheelTriangleGeometry.arcContribution arcPlus arcMinus
    vadd vsub vsmul quarterTurn dot cross
  ring

theorem gap_arc_cross_identity {f R L : Point} {v : ℝ}
    (hf : sqNorm f = 1) (hR : R = arcPlus f v) (hL : L = arcMinus f v) :
    DiskCovering.Geometry.Wheel.WheelArcCalculus.segment v + cross L R / 2 = v := by
  rw [hR, hL]
  calc
    _ = v + Real.sin v * Real.cos v * (sqNorm f - 1) := by
      unfold DiskCovering.Geometry.Wheel.WheelArcCalculus.segment arcPlus arcMinus
        vadd vsub vsmul quarterTurn cross sqNorm
      ring
    _ = v := by rw [hf]; ring

/-- Pure coordinate cancellation of the straight part, with all vertices
explicit. This identity is valid for self-intersecting or degenerate chains. -/
theorem straight_chain_identity (o p p' c d R L : Point) :
    -signedTriangleArea o p p' + signedTriangleArea d p p' +
      DiskCovering.Geometry.Basic.PentagonArea.signedArea R c p d L =
    (cross o p' - cross o p + cross c p - cross d p' +
      cross R c + cross d L + cross L R) / 2 := by
  unfold signedTriangleArea DiskCovering.Geometry.Basic.PentagonArea.signedArea cross vsub
  ring

/-- One signed chain cell. All residual cross products have a cyclic
difference form, so their finite sum vanishes independently of orientations. -/
theorem signed_chain_identity {o p p' c d L R L' e f : Point} {u v : ℝ}
    (hL : L = arcPlus e u) (hR : R = arcMinus e u)
    (hf : sqNorm f = 1) (hRgap : R = arcPlus f v) (hLgap : L' = arcMinus f v) :
    -signedTriangleArea o p p' + signedTriangleArea d p p' +
      DiskCovering.Geometry.Basic.PentagonArea.signedArea R c p d L' +
      DiskCovering.Geometry.Wheel.WheelTriangleGeometry.arcContribution e u c + DiskCovering.Geometry.Wheel.WheelArcCalculus.segment v =
    u + v + (cross o p' - cross o p + cross c p - cross d p' +
      cross d L' - cross c L) / 2 := by
  rw [straight_chain_identity, own_arc_cross_identity hL hR]
  have hgap := gap_arc_cross_identity hf hRgap hLgap
  have hcross : cross R c = -cross c R := by unfold cross; ring
  rw [hcross]
  linarith

end
end DiskCovering.N10.Lower.Geometry.EarAreaGeometry

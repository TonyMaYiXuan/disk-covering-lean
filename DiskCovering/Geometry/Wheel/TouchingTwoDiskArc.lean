module

public import DiskCovering.Geometry.Wheel.UnitArcView

@[expose] public section

/-!
The exact endpoint geometry after two complete circular
footprints touch. This module proves the h bound from actual circle equations
at p, the two outside endpoints and their shared unit-circle endpoint. It
does not replace the still separate theorem that deforms arbitrary
overlapping footprints to such a touching pair of at least equal total span.

No view-angle, radial h-bound, separation inequality or final contradiction
is an input. Zero-length pieces are excluded here because a maximizing pair
can be chosen with both footprints nontrivial; the zero case belongs to the
continuous maximization reduction, not to the circle-triangle identity.
-/

namespace DiskCovering.Geometry.Wheel.TouchingTwoDiskArc
open DiskCovering.Geometry.Basic (cross length sqNorm vsub)

open DiskCovering.Geometry.Wheel.RelativeBoundaryAngle Circle.CircleTriangleSine DiskCovering.Geometry.Wheel.UnitArcView
open Basic.VectorAngle DiskCovering.Geometry.Wheel.TwoDiskViewCalculus DiskCovering.Geometry.Wheel.TwoDiskArcCalculus
noncomputable section

theorem smaller_chord_of_behind {p : Point} {x theta : ℝ}
    (hx0 : 0 ≤ x) (hxt : x ≤ theta) (htpi : theta ≤ Real.pi)
    (hbehind : length p < Real.cos (theta/2)) :
    length p < Real.cos (x/2) := by
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ x/2 by linarith)
    (show theta/2 ≤ Real.pi by linarith [Real.pi_pos])
    (show x/2 ≤ theta/2 by linarith)
  exact hbehind.trans_le hcos

/-- Actual touching-footprint theorem. The two circles pass through the
same p and the same unit-circle contact J. Their other unit-circle endpoints
are A and B in the displayed positive cyclic order. -/
theorem height_le_length {p cL cR : Point} {Q x y r : ℝ}
    (hr0 : 0 < r) (hrhalf : r < 1/2)
    (hx0 : 0 < x) (hy0 : 0 < y)
    (hxmax : x ≤ 2*Real.arcsin r) (hymax : y ≤ 2*Real.arcsin r)
    (hpunit : sqNorm p < 1)
    (hpL : sqDist p cL = r^2) (hpR : sqDist p cR = r^2)
    (hA : sqDist (unitPoint Q) cL = r^2)
    (hJL : sqDist (unitPoint (Q+x)) cL = r^2)
    (hJR : sqDist (unitPoint (Q+x)) cR = r^2)
    (hB : sqDist (unitPoint (Q+x+y)) cR = r^2) :
    height r (x+y) ≤ length p := by
  by_contra! hdeep
  have ht0 : 0 < x+y := by linarith
  have htmax : x+y ≤ 4*Real.arcsin r := by linarith
  have htpi : x+y < Real.pi := htmax.trans_lt (four_arcsin_lt_pi hr0 hrhalf)
  have hbehind : length p < Real.cos ((x+y)/2) :=
    hdeep.trans_le (height_le_chord ht0.le htpi.le)
  have hxpi : x < Real.pi := by linarith
  have hypi : y < Real.pi := by linarith
  have hbehindX := smaller_chord_of_behind hx0.le (by linarith : x ≤ x+y) htpi.le hbehind
  have hbehindY := smaller_chord_of_behind hy0.le (by linarith : y ≤ x+y) htpi.le hbehind
  have hcX := endpoint_cross_pos_of_behind (Q := Q) hx0 hxpi hbehindX
  have hcY := endpoint_cross_pos_of_behind (Q := Q+x) hy0 hypi hbehindY
  have hcT := endpoint_cross_pos_of_behind (Q := Q) ht0 htpi hbehind
  let u := vsub (unitPoint Q) p
  let v := vsub (unitPoint (Q+x)) p
  let w := vsub (unitPoint (Q+x+y)) p
  have hcT' : 0 < cross u w := by
    dsimp [u,w]
    convert hcT using 1
    congr 3; ring
  have hsum : angle u v+angle v w = angle u w := angle_add_of_cross_pos hcX hcY hcT'
  have hleft : view r x ≤ angle u v :=
    actual_view_le_of_circle_endpoints hr0 hx0.le hxpi.le hpunit hpL hA hJL hcX.le
  have hright : view r y ≤ angle v w :=
    actual_view_le_of_circle_endpoints hr0 hy0.le hypi.le hpunit hpR hJR hB hcY.le
  have hjensen := view_midpoint_le hr0 hrhalf ⟨hx0.le,hxmax⟩ ⟨hy0.le,hymax⟩
  have hview : 2*view r ((x+y)/2) ≤ arcView p Q (x+y) := by
    have hcompare : 2*view r ((x+y)/2) ≤ angle u w := by linarith
    convert hcompare using 1
    dsimp [arcView,u,w]; congr 3; ring
  exact (not_lt_of_ge (height_le_length_of_view hr0 hrhalf ht0 htmax hview)) hdeep

/-- An enlargement can change both centers and the initial angle. Only p
and the physical radius are retained. The output is transported back to the
original covered span by the already proved monotonicity of h. -/
theorem height_le_length_of_longer_touching_pair {p cL cR : Point} {Q x y theta r : ℝ}
    (hr0 : 0 < r) (hrhalf : r < 1/2)
    (ht0 : 0 ≤ theta) (htxy : theta ≤ x+y)
    (hx0 : 0 < x) (hy0 : 0 < y)
    (hxmax : x ≤ 2*Real.arcsin r) (hymax : y ≤ 2*Real.arcsin r)
    (hpunit : sqNorm p < 1)
    (hpL : sqDist p cL = r^2) (hpR : sqDist p cR = r^2)
    (hA : sqDist (unitPoint Q) cL = r^2)
    (hJL : sqDist (unitPoint (Q+x)) cL = r^2)
    (hJR : sqDist (unitPoint (Q+x)) cR = r^2)
    (hB : sqDist (unitPoint (Q+x+y)) cR = r^2) :
    height r theta ≤ length p := by
  have htmax : x+y ≤ 4*Real.arcsin r := by linarith
  have hmono := height_monotoneOn hr0 hrhalf
    (show theta ∈ Set.Icc (0 : ℝ) (4*Real.arcsin r) from ⟨ht0,htxy.trans htmax⟩)
    (show x+y ∈ Set.Icc (0 : ℝ) (4*Real.arcsin r) from ⟨by linarith,htmax⟩) htxy
  exact hmono.trans (height_le_length hr0 hrhalf hx0 hy0 hxmax hymax
    hpunit hpL hpR hA hJL hJR hB)

end
end DiskCovering.Geometry.Wheel.TouchingTwoDiskArc

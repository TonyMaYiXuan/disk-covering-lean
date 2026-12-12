module

public import DiskCovering.Geometry.Basic.Plane

@[expose] public section

/-! Exact bounds on the three kinds of nearest-center cells in the 19-point
triangular lattice. Coordinates `(x,y)` have squared norm `3*x^2+y^2`.
The outer cells are intersected with the disk of squared radius 13.
All inequalities are closed, so ties and boundary points are included. -/

namespace DiskCovering.N19.Upper

theorem hexagon_cell_bound (x y : ℝ)
    (hx0 : -(1/2 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hp0 : -1 ≤ x+y) (hp1 : x+y ≤ 1)
    (hm0 : -1 ≤ x-y) (hm1 : x-y ≤ 1) :
    3*x^2+y^2 ≤ 1 := by
  by_cases hx : 0 ≤ x
  · have hb := mul_nonneg (show 0 ≤ 1-x-y by linarith)
        (show 0 ≤ 1-x+y by linarith)
    have hf := mul_nonneg hx (show 0 ≤ 1/2-x by linarith)
    nlinarith only [hb, hf]
  · have hb := mul_nonneg (show 0 ≤ 1+x-y by linarith)
        (show 0 ≤ 1+x+y by linarith)
    have hf := mul_nonneg (show 0 ≤ -x by linarith)
        (show 0 ≤ 1/2+x by linarith)
    nlinarith only [hb, hf]

theorem corner_cell_bound (x y : ℝ) (hunit : 3*x^2+y^2 ≤ 13)
    (hx : 3/2 ≤ x) (hp : 1 ≤ x+y) (hm : 1 ≤ x-y) :
    3*(x-2)^2+y^2 ≤ 1 := by
  by_cases h2 : 2 ≤ x
  · nlinarith only [hunit, h2]
  · have hb := mul_nonneg (show 0 ≤ x-1-y by linarith)
        (show 0 ≤ x-1+y by linarith)
    have hf := mul_nonneg (show 0 ≤ x-3/2 by linarith)
        (show 0 ≤ 2-x by linarith)
    nlinarith only [hb, hf]

theorem outer_strip_bound (u v : ℝ) (hunit : u^2+3*v^2 ≤ 13)
    (hv0 : -(1/2 : ℝ) ≤ v) (hv1 : v ≤ 1/2)
    (hp : 2 ≤ u+v) (hm : 2 ≤ u-v) :
    (u-3)^2+3*v^2 ≤ 1 := by
  by_cases hhigh : 7/2 ≤ u
  · nlinarith only [hunit, hhigh]
  · by_cases hmid : 5/2 ≤ u
    · have hu := mul_nonneg (show 0 ≤ u-5/2 by linarith)
          (show 0 ≤ 7/2-u by linarith)
      have hv := mul_nonneg (show 0 ≤ 1/2-v by linarith)
          (show 0 ≤ 1/2+v by linarith)
      nlinarith only [hu, hv]
    · have hb := mul_nonneg (show 0 ≤ u-2-v by linarith)
          (show 0 ≤ u-2+v by linarith)
      have hf := mul_nonneg (show 0 ≤ u-2 by linarith)
          (show 0 ≤ 5/2-u by linarith)
      nlinarith only [hb, hf]

theorem side_cell_bound (x y : ℝ) (hunit : 3*x^2+y^2 ≤ 13)
    (hx : 1 ≤ x) (hp : 2 ≤ x+y)
    (hm0 : -1 ≤ x-y) (hm1 : x-y ≤ 1) :
    3*(x-3/2)^2+(y-3/2)^2 ≤ 1 := by
  have hu : ((3*x+y)/2)^2+3*((y-x)/2)^2 ≤ 13 := by
    nlinarith only [hunit]
  have h := outer_strip_bound ((3*x+y)/2) ((y-x)/2) hu
    (by linarith) (by linarith) (by linarith) (by linarith)
  nlinarith only [h]

end DiskCovering.N19.Upper

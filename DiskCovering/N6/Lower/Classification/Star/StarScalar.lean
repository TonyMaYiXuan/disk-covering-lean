module

public import DiskCovering.N6.Lower.Energy.ThreeWeightComparison

@[expose] public section

/-! The rational six-arc deficit window implies the general three-weight
budget.  The trigonometric weights and their error bounds are supplied by
StarAngles; the algebraic comparison has one shared provider. -/

namespace DiskCovering.N6.Lower.Classification.Star.StarScalar

theorem weighted_average_bound
    (u0 u1 u2 E D z0 z1 z2 w0 w1 w2 : ℝ)
    (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hE : 0 ≤ E)
    (hsum : u0 + u1 + u2 + E = D) (hD : D ≤ 23 / 50)
    (hw0 : 2 / 3 ≤ w0) (hw1 : 2 / 3 ≤ w1) (hw2 : 2 / 3 ≤ w2)
    (hd0 : |w0 - z0| ≤ E) (hd1 : |w1 - z1| ≤ E) (hd2 : |w2 - z2| ≤ E)
    (h01 : (u0-u1)*(z0-z1) ≤ 0)
    (h02 : (u0-u2)*(z0-z2) ≤ 0)
    (h12 : (u1-u2)*(z1-z2) ≤ 0) :
    u0*w0 + u1*w1 + u2*w2 ≤ D/3 * (w0+w1+w2) := by
  exact DiskCovering.N6.Lower.Energy.ThreeWeightComparison.weighted_average_bound u0 u1 u2 E D
    z0 z1 z2 w0 w1 w2 hu0 hu1 hu2 hE hsum (by linarith)
    hd0 hd1 hd2 h01 h02 h12

end DiskCovering.N6.Lower.Classification.Star.StarScalar

module

public import DiskCovering.Geometry.Basic.Planar

@[expose] public section

/-! Finite coordinate identities for strict support, the triangular barrier,
and the four-point Radon reduction. All identities are proved by the kernel
ring normalizer, over the project's existing Point and sqDist definitions.
Adapted from the supplied 2026-10-20 algebra proposal, without a second plane
or radius definition. -/

namespace DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra
open DiskCovering.Geometry.Basic (sqNorm)
noncomputable section

def mix3 (u v : ℝ) (a b c : Point) : Point :=
  ((1-u-v)*a.1 + u*b.1 + v*c.1, (1-u-v)*a.2 + u*b.2 + v*c.2)
def step (t : ℝ) (y c : Point) : Point :=
  (y.1 + t*(c.1-y.1), y.2 + t*(c.2-y.2))
def orient2 (a b c : Point) : ℝ :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

theorem weighted_sqdist_variance (u v : ℝ) (a b c p : Point) :
    (1-u-v)*sqDist p a + u*sqDist p b + v*sqDist p c =
    sqDist p (mix3 u v a b c) +
    ((1-u-v)*sqDist a (mix3 u v a b c) +
     u*sqDist b (mix3 u v a b c) + v*sqDist c (mix3 u v a b c)) := by
  dsimp only [sqDist, mix3]
  ring

theorem variance_height_defect (u v : ℝ) (a b c : Point) :
    (1-u-v)*sqDist a (mix3 u v a b c) +
    u*sqDist b (mix3 u v a b c) + v*sqDist c (mix3 u v a b c) =
    (1-u-v)*sqNorm a + u*sqNorm b + v*sqNorm c - sqNorm (mix3 u v a b c) := by
  dsimp only [sqDist, sqNorm, mix3]
  ring

theorem dual_normalization_without_division (u v : ℝ) (a b c p : Point) :
    (1-u-v)*(sqDist p a-sqDist p (mix3 u v a b c)) +
    u*(sqDist p b-sqDist p (mix3 u v a b c)) +
    v*(sqDist p c-sqDist p (mix3 u v a b c)) =
    (1-u-v)*sqNorm a + u*sqNorm b + v*sqNorm c - sqNorm (mix3 u v a b c) := by
  dsimp only [sqDist, sqNorm, mix3]
  ring

theorem envelope_branch (q x c : Point) :
    sqDist q x - sqNorm x - sqDist q c =
    2*(q.1*(c.1-x.1)+q.2*(c.2-x.2))-sqNorm c := by
  dsimp only [sqDist, sqNorm]
  ring

theorem affine_distance_difference (p a b : Point) :
    sqDist p a-sqDist p b =
    2*(p.1*(b.1-a.1)+p.2*(b.2-a.2))+sqNorm a-sqNorm b := by
  dsimp only [sqDist, sqNorm]
  ring

theorem projection_quadratic (t : ℝ) (x y c : Point) :
    sqDist x (step t y c)-sqDist x y =
    -2*t*((x.1-y.1)*(c.1-y.1)+(x.2-y.2)*(c.2-y.2)) + t^2*sqDist c y := by
  dsimp only [sqDist, step]
  ring

theorem corner_maximum_identity (u v h0 h1 h2 : ℝ) :
    (1-u-v)*h0+u*h1+v*h2-h0 = u*(h1-h0)+v*(h2-h0) := by
  ring

def r0 (_a b c d : Point) : ℝ := orient2 b c d
def r1 (a _b c d : Point) : ℝ := -orient2 a c d
def r2 (a b _c d : Point) : ℝ := orient2 a b d
def r3 (a b c _d : Point) : ℝ := -orient2 a b c

theorem radon_sum (a b c d : Point) :
    r0 a b c d+r1 a b c d+r2 a b c d+r3 a b c d = 0 := by
  dsimp only [r0,r1,r2,r3,orient2]
  ring

theorem radon_x (a b c d : Point) :
    r0 a b c d*a.1+r1 a b c d*b.1+r2 a b c d*c.1+r3 a b c d*d.1 = 0 := by
  dsimp only [r0,r1,r2,r3,orient2]
  ring

theorem radon_y (a b c d : Point) :
    r0 a b c d*a.2+r1 a b c d*b.2+r2 a b c d*c.2+r3 a b c d*d.2 = 0 := by
  dsimp only [r0,r1,r2,r3,orient2]
  ring

theorem radon_edge_01 (a b c d : Point) :
    orient2 c d a*orient2 c d b = -(r0 a b c d*r1 a b c d) := by
  dsimp only [r0,r1,orient2]
  ring

theorem radon_edge_02 (a b c d : Point) :
    orient2 b d a*orient2 b d c = -(r0 a b c d*r2 a b c d) := by
  dsimp only [r0,r2,orient2]
  ring

theorem radon_edge_03 (a b c d : Point) :
    orient2 b c a*orient2 b c d = -(r0 a b c d*r3 a b c d) := by
  dsimp only [r0,r3,orient2]
  ring

theorem radon_edge_12 (a b c d : Point) :
    orient2 a d b*orient2 a d c = -(r1 a b c d*r2 a b c d) := by
  dsimp only [r1,r2,orient2]
  ring

theorem radon_edge_13 (a b c d : Point) :
    orient2 a c b*orient2 a c d = -(r1 a b c d*r3 a b c d) := by
  dsimp only [r1,r3,orient2]
  ring

theorem radon_edge_23 (a b c d : Point) :
    orient2 a b c*orient2 a b d = -(r2 a b c d*r3 a b c d) := by
  dsimp only [r2,r3,orient2]
  ring

theorem star_residual_weights (la lb ma mb t : ℝ) :
    t+(ma-t*la)+(mb-t*lb)+((1-ma-mb)-t*(1-la-lb)) = 1 := by
  ring

theorem star_reconstruction_x (la lb ma mb t : ℝ) (a b c : Point) :
    t*(la*a.1+lb*b.1+(1-la-lb)*c.1)+(ma-t*la)*a.1+(mb-t*lb)*b.1+
      ((1-ma-mb)-t*(1-la-lb))*c.1 = ma*a.1+mb*b.1+(1-ma-mb)*c.1 := by
  ring

theorem star_reconstruction_y (la lb ma mb t : ℝ) (a b c : Point) :
    t*(la*a.2+lb*b.2+(1-la-lb)*c.2)+(ma-t*la)*a.2+(mb-t*lb)*b.2+
      ((1-ma-mb)-t*(1-la-lb))*c.2 = ma*a.2+mb*b.2+(1-ma-mb)*c.2 := by
  ring

end
end DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra

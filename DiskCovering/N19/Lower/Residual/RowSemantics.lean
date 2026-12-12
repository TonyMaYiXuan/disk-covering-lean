module

public import DiskCovering.N19.Lower.Residual.HalfInput

@[expose] public section

/-! Exact geometric identities and inequalities for the N19 half-model row
classes.  All vectors below are points in the plane; interval and capacity
hypotheses are stated separately from the finite dual certificates. -/
namespace DiskCovering.N19.Lower.Residual.Hexagon.RowSemantics
open Geometry.Basic (dot dot_le_length_mul length length_le_of_sq_le length_nonneg length_sq sqNorm vsub)

open DiskCovering.N19.Lower.Residual.Hexagon.HalfInput DiskCovering.N19.Lower.Residual.Hexagon.GramDual
open scoped BigOperators

/-- The nine source vectors, in precisely the source model's order. -/
def sourceVectors (u w z v p q t : Point) : Fin 9 → Point :=
  ![(1, 0), (0, 1), u, w, z, v, p, q, t]

theorem dot_self (v : Point) : dot v v = sqNorm v := by
  unfold dot sqNorm
  ring

theorem distance_row (v w : Point) :
    dot v v + dot w w - 2 * dot v w = sqDist v w := by
  unfold dot sqDist
  ring

/-- A coordinate interval gives the exact secant bound for its square. -/
theorem interval_square {l x u : ℝ} (hl : l ≤ x) (hu : x ≤ u) :
    x ^ 2 - (l + u) * x ≤ -l * u := by
  have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) (sub_nonpos.mpr hu)
  nlinarith

/-- This is the nontrivial coordinate-box row for each of u, w and z. -/
theorem coordinate_norm_row (v : Point) {lx ux ly uy : ℝ}
    (hx : lx ≤ v.1 ∧ v.1 ≤ ux) (hy : ly ≤ v.2 ∧ v.2 ≤ uy) :
    sqNorm v - ((lx + ux) * v.1 + (ly + uy) * v.2) ≤
      -(lx * ux + ly * uy) := by
  have h₁ := interval_square hx.1 hx.2
  have h₂ := interval_square hy.1 hy.2
  unfold sqNorm
  linarith

/-- Equal distances to the actual support center t produce the equality
row used for the common endpoint v and the fixed endpoint w. -/
theorem equal_distance_row (v w t : Point) (h : sqDist v t = sqDist w t) :
    dot v v - 2 * dot v t - dot w w + 2 * dot w t = 0 := by
  unfold sqDist at h
  unfold dot
  nlinarith

/-- The other unit-circle center is `u+w-z`; the original ten-term row
is exactly its squared distance to the actual point v. -/
theorem opposite_center_row (u w z v : Point) :
    dot v v + dot u u + dot w w + dot z z + 2 * dot u w -
      2 * dot u z - 2 * dot w z - 2 * dot u v - 2 * dot w v + 2 * dot z v =
    sqDist v (u.1 + w.1 - z.1, u.2 + w.2 - z.2) := by
  unfold dot sqDist
  ring

/-- A unit normal and a true covering disk give the projection upper row. -/
theorem projection_upper (n v z : Point) (hn : length n = 1)
    (hd : sqDist v z ≤ 1) : dot n v ≤ 1 + dot n z := by
  have hdiff : sqNorm (vsub v z) ≤ (1 : ℝ) ^ 2 := by
    simpa [sqNorm, vsub, sqDist] using hd
  have hlen := length_le_of_sq_le (p := vsub v z) (by norm_num : (0 : ℝ) ≤ 1) hdiff
  have hdot := dot_le_length_mul n (vsub v z)
  rw [hn, one_mul] at hdot
  have he : dot n (vsub v z) = dot n v - dot n z := by
    unfold dot vsub
    ring
  rw [he] at hdot
  linarith

/-- The sector cone and the projection interval give the exact quadratic
secant row, without replacing the two-dimensional geometry by a free PSD
matrix. -/
theorem sector_norm_row (n v : Point) {c lo hi : ℝ}
    (hc : 0 ≤ c) (hcone : c * length v ≤ dot n v)
    (hlo : lo ≤ dot n v) (hhi : dot n v ≤ hi) :
    c ^ 2 * sqNorm v - (lo + hi) * dot n v ≤ -lo * hi := by
  have hv := length_nonneg v
  have hp : 0 ≤ c * length v := mul_nonneg hc hv
  have hp' : 0 ≤ dot n v := hp.trans hcone
  have hs : (c * length v) ^ 2 ≤ (dot n v) ^ 2 := (sq_le_sq₀ hp hp').mpr hcone
  have he : (c * length v) ^ 2 = c ^ 2 * sqNorm v := by
    rw [mul_pow, length_sq]
  rw [he] at hs
  have hsec := interval_square hlo hhi
  linarith

/-- Each of the 135 capacity rows follows from the genuine capacity and
its corresponding proved affine upper bound. -/
theorem capacity_row {capacity normSquared slope intercept trueCapacity : ℝ}
    (hactual : capacity ≤ trueCapacity)
    (hline : trueCapacity ≤ slope * normSquared + intercept) :
    capacity - slope * normSquared ≤ intercept := by linarith

end DiskCovering.N19.Lower.Residual.Hexagon.RowSemantics

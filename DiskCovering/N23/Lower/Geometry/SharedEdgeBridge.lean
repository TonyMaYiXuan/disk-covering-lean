module

public import DiskCovering.N23.Lower.Classification.Incidence
public import DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry

@[expose] public section

/-! The two face witnesses at a shared edge must use its same two
physical endpoints. The resulting third-vertex bound is uniform on the
whole chord interval, and does not choose the two witnesses independently
after discarding their common edge. -/
namespace DiskCovering.N23.Lower.Geometry.SharedEdgeBridge
open DiskCovering.Geometry.Basic (dot dot_le_length_mul length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)

open Energy.SupportCapacity.SupportCapacityGeometry

theorem midpoint_bound {a b w : Point} {r : ℝ}
    (ha : sqDist w a≤r^2) (hb : sqDist w b≤r^2) :
    length (vsub w (edgeMidpoint a b))≤
      Real.sqrt (r^2-(length (vsub a b)/2)^2) := by
  have hl:=midpoint_lens_square ha hb
  change sqDist w (edgeMidpoint a b)+(length (vsub a b)/2)^2≤r^2 at hl
  have hn : 0≤sqDist w (edgeMidpoint a b) := by unfold sqDist;positivity
  have hr : 0≤r^2-(length (vsub a b)/2)^2 := by
    linarith
  have hs:=Real.sq_sqrt hr
  have hw:=length_sq (vsub w (edgeMidpoint a b))
  change (length (vsub w (edgeMidpoint a b)))^2=sqDist w (edgeMidpoint a b) at hw
  nlinarith [length_nonneg (vsub w (edgeMidpoint a b)),
    Real.sqrt_nonneg (r^2-(length (vsub a b)/2)^2)]

theorem third_vertices {a b s t w z : Point} {r : ℝ} (hr : 0≤r)
    (hwa : sqDist w a≤r^2) (hwb : sqDist w b≤r^2) (hws : sqDist w s≤r^2)
    (hza : sqDist z a≤r^2) (hzb : sqDist z b≤r^2) (hzt : sqDist z t≤r^2) :
    length (vsub s t)≤2*r+2*Real.sqrt (r^2-(length (vsub a b)/2)^2) := by
  have hw:=midpoint_bound hwa hwb
  have hz:=midpoint_bound hza hzb
  have hws' : length (vsub w s)≤r := by
    have hh:=length_sq (vsub w s)
    change (length (vsub w s))^2=sqDist w s at hh
    nlinarith [length_nonneg (vsub w s)]
  have hzt' : length (vsub z t)≤r := by
    have hh:=length_sq (vsub z t)
    change (length (vsub z t))^2=sqDist z t at hh
    nlinarith [length_nonneg (vsub z t)]
  have hmid:=length_vsub_triangle w (edgeMidpoint a b) z
  rw [length_vsub_swap (edgeMidpoint a b) z] at hmid
  have hfirst:=length_vsub_triangle s w t
  have hlast:=length_vsub_triangle w z t
  rw [length_vsub_swap s w] at hfirst
  linarith

/-- The common-edge constraint as a single convex energy inequality.
The positive part is necessary: third vertices can be closer than 2r. -/
theorem third_vertices_energy {a b s t w z : Point} {r : ℝ} (hr : 0≤r)
    (hwa : sqDist w a≤r^2) (hwb : sqDist w b≤r^2) (hws : sqDist w s≤r^2)
    (hza : sqDist z a≤r^2) (hzb : sqDist z b≤r^2) (hzt : sqDist z t≤r^2) :
    sqDist a b+(max (length (vsub s t)-2*r) 0)^2≤4*r^2 := by
  have h:=third_vertices hr hwa hwb hws hza hzb hzt
  have hl:=midpoint_lens_square hwa hwb
  change sqDist w (edgeMidpoint a b)+(length (vsub a b)/2)^2≤r^2 at hl
  have hn : 0≤sqDist w (edgeMidpoint a b) := by unfold sqDist;positivity
  have hs : 0≤r^2-(length (vsub a b)/2)^2 := by linarith
  have hsq:=Real.sq_sqrt hs
  have hlen:=length_sq (vsub a b)
  change (length (vsub a b))^2=sqDist a b at hlen
  have hmax : max (length (vsub s t)-2*r) 0≤
      2*Real.sqrt (r^2-(length (vsub a b)/2)^2) := by
    apply max_le
    · linarith
    · positivity
  have hmax0 : 0≤max (length (vsub s t)-2*r) 0 := le_max_right _ _
  have hmaxsq:=(sq_le_sq₀ hmax0 (by positivity)).mpr hmax
  nlinarith

/-- A nonnegative scalar price gives a global supporting line for the
positive-part bridge cost; no interval around a proposed minimizer is used. -/
theorem bridge_cost_price {d r p : ℝ} (hp : 0≤p) :
    2*p*(d-2*r)-p^2≤(max (d-2*r) 0)^2 := by
  have hmax:=le_max_left (d-2*r) 0
  have hm:=mul_le_mul_of_nonneg_left hmax (show 0≤2*p by positivity)
  nlinarith [sq_nonneg (max (d-2*r) 0-p)]

theorem bridge_direction_price {s t e : Point} {r p : ℝ}
    (he : sqNorm e≤1) (hp : 0≤p) :
    2*p*dot e (vsub s t)-4*p*r-p^2≤
      (max (length (vsub s t)-2*r) 0)^2 := by
  have hel : length e≤1 := length_le_of_sq_le (by norm_num) (by simpa using he)
  have hdot:=dot_le_length_mul e (vsub s t)
  have hl:=mul_le_mul_of_nonneg_right hel (length_nonneg (vsub s t))
  have hd : dot e (vsub s t)≤length (vsub s t) := by nlinarith
  have hm:=mul_le_mul_of_nonneg_left hd (show 0≤2*p by positivity)
  have hpc:=bridge_cost_price (d := length (vsub s t)) (r := r) hp
  linarith

end DiskCovering.N23.Lower.Geometry.SharedEdgeBridge

namespace DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover
open DiskCovering.N23.Lower.Classification (StrictVoronoiCover)
open DiskCovering.Geometry.Basic (length vsub)

variable (D : StrictVoronoiCover)

/-- Applied to two original faces, all six radius inequalities come from
their original nearest-point witnesses, with no extra geometric premise. -/
theorem shared_edge_bridge (f g : D.Face) {a b s t : Fin D.m}
    (hfa : a∈f.val) (hfb : b∈f.val) (hfs : s∈f.val)
    (hga : a∈g.val) (hgb : b∈g.val) (hgt : t∈g.val) :
    length (vsub (D.center s) (D.center t))≤2*D.rho+
      2*Real.sqrt (D.rho^2-(length (vsub (D.center a) (D.center b))/2)^2) :=
  DiskCovering.N23.Lower.Geometry.SharedEdgeBridge.third_vertices D.radius_nonneg
    (D.witness_rods f hfa) (D.witness_rods f hfb) (D.witness_rods f hfs)
    (D.witness_rods g hga) (D.witness_rods g hgb) (D.witness_rods g hgt)

theorem shared_edge_energy (f g : D.Face) {a b s t : Fin D.m}
    (hfa : a∈f.val) (hfb : b∈f.val) (hfs : s∈f.val)
    (hga : a∈g.val) (hgb : b∈g.val) (hgt : t∈g.val) :
    sqDist (D.center a) (D.center b)+
      (max (length (vsub (D.center s) (D.center t))-2*D.rho) 0)^2≤4*D.rho^2 :=
  DiskCovering.N23.Lower.Geometry.SharedEdgeBridge.third_vertices_energy D.radius_nonneg
    (D.witness_rods f hfa) (D.witness_rods f hfb) (D.witness_rods f hfs)
    (D.witness_rods g hga) (D.witness_rods g hgb) (D.witness_rods g hgt)

end DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover

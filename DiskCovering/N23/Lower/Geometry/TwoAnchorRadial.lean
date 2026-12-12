module

public import DiskCovering.Geometry.Circle.CircleArcConvexity

@[expose] public section

/-! A radial constraint from two original unit-circle anchors in one
disk about the same point.  The mean-square identity keeps that common
point and its midpoint projection.  The threshold theorem uses only a
fixed cosine upper bound and a quadratic inequality, with no inverse
radius, square-root branch, extremizer, or numerical search. -/
namespace DiskCovering.N23.Lower.Geometry.TwoAnchorRadial
open DiskCovering.Geometry.Basic (dot dot_comm dot_le_length_mul length length_nonneg length_sq sqDist_eq vadd vsmul vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Circle.CircleArcConvexity
noncomputable section

theorem unit_anchor_quadratic {p : Point} {lo hi r : ℝ}
    (hspan : hi-lo∈Set.Icc (0 : ℝ) Real.pi)
    (hlo : sqDist (unitPoint lo) p≤r^2)
    (hhi : sqDist (unitPoint hi) p≤r^2) :
    1+(length p)^2-2*length p*Real.cos ((hi-lo)/2)≤r^2 := by
  let C := Real.cos ((hi-lo)/2)
  let M := unitPoint ((lo+hi)/2)
  have hC : 0≤C := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [hspan.1,Real.pi_pos],
      by linarith [hspan.2]⟩
  have hdots : dot p (unitPoint lo)+dot p (unitPoint hi)=2*C*dot p M := by
    calc
      _ = dot p (vadd (unitPoint lo) (unitPoint hi)) := by unfold dot vadd; ring
      _ = _ := by rw [unit_pair_sum]; dsimp only [C,M,dot,vsmul]; ring
  have hleft : 1+(length p)^2-2*dot p (unitPoint lo)≤r^2 := by
    simpa only [sqDist_eq,unitPoint_sqNorm,dot_comm (unitPoint lo) p,
      length_sq] using hlo
  have hright : 1+(length p)^2-2*dot p (unitPoint hi)≤r^2 := by
    simpa only [sqDist_eq,unitPoint_sqNorm,dot_comm (unitPoint hi) p,
      length_sq] using hhi
  have hprojection : dot p M≤length p := by
    have h := dot_le_length_mul p M
    simpa only [M,unitPoint_length,mul_one] using h
  have hm := mul_le_mul_of_nonneg_left hprojection (by positivity : 0≤2*C)
  change 1+(length p)^2-2*length p*C≤r^2
  nlinarith only [hleft,hright,hdots,hm]

private theorem boundary_unitPoint (t : ℝ) :
    unitPoint (2*Real.pi*t)=boundaryPoint t := by
  simp only [unitPoint,DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint,boundaryPoint,one_mul]

/-- The original lift parameters are in turns; their difference is the
complete original interval span.  No smaller subarc is substituted. -/
theorem two_anchor_quadratic {p : Point} {lo hi r : ℝ}
    (hspan : hi-lo∈Set.Icc (0 : ℝ) (1/2))
    (hlo : sqDist (boundaryPoint lo) p≤r^2)
    (hhi : sqDist (boundaryPoint hi) p≤r^2) :
    1+(length p)^2-2*length p*Real.cos (Real.pi*(hi-lo))≤r^2 := by
  have hscale0 := mul_nonneg (show (0 : ℝ)≤2*Real.pi by positivity) hspan.1
  have hscale1 := mul_le_mul_of_nonneg_left hspan.2
    (show (0 : ℝ)≤2*Real.pi by positivity)
  have hinterval : 2*Real.pi*hi-2*Real.pi*lo∈Set.Icc (0 : ℝ) Real.pi := by
    constructor <;> nlinarith only [hscale0,hscale1]
  have hl : sqDist (unitPoint (2*Real.pi*lo)) p≤r^2 := by
    simpa only [boundary_unitPoint] using hlo
  have hh : sqDist (unitPoint (2*Real.pi*hi)) p≤r^2 := by
    simpa only [boundary_unitPoint] using hhi
  have h := unit_anchor_quadratic hinterval hl hh
  rw [show (2*Real.pi*hi-2*Real.pi*lo)/2=Real.pi*(hi-lo) by ring] at h
  exact h

theorem two_anchor_quadratic_of_rods {p : Point} {lo hi r : ℝ}
    (hr : 0≤r) (hspan : hi-lo∈Set.Icc (0 : ℝ) (1/2))
    (hlo : length (vsub (boundaryPoint lo) p)≤r)
    (hhi : length (vsub (boundaryPoint hi) p)≤r) :
    1+(length p)^2-2*length p*Real.cos (Real.pi*(hi-lo))≤r^2 := by
  have hl : sqDist (boundaryPoint lo) p≤r^2 := by
    have h := (sq_le_sq₀ (length_nonneg _) hr).mpr hlo
    rw [length_sq] at h
    exact h
  have hh : sqDist (boundaryPoint hi) p≤r^2 := by
    have h := (sq_le_sq₀ (length_nonneg _) hr).mpr hhi
    rw [length_sq] at h
    exact h
  exact two_anchor_quadratic hspan hl hh

/-- A fixed cosine gate can be consumed directly.  The factorization
is valid on 0 <= length p <= b <= C; this is why the comparison C >= b
is an explicit premise rather than an unstated monotonicity claim. -/
theorem radius_gt_of_quadratic {p : Point} {r b C c : ℝ}
    (hquad : 1+(length p)^2-2*length p*c≤r^2)
    (_hb : 0≤b) (hbC : b≤C) (hc : c≤C)
    (hgate : r^2<1+b^2-2*b*C) :
    b<length p := by
  by_contra hn
  have hle : length p≤b := le_of_not_gt hn
  have hprod := mul_nonneg_of_nonpos_of_nonpos
    (sub_nonpos.mpr hle)
    (show length p+b-2*C≤0 by linarith only [hle,hbC])
  have hcos := mul_le_mul_of_nonneg_left hc
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (length_nonneg p))
  nlinarith only [hquad,hprod,hcos,hgate]

theorem two_anchor_radius_gt {p : Point} {lo hi r b C : ℝ}
    (hspan : hi-lo∈Set.Icc (0 : ℝ) (1/2))
    (hlo : sqDist (boundaryPoint lo) p≤r^2)
    (hhi : sqDist (boundaryPoint hi) p≤r^2)
    (hb : 0≤b) (hbC : b≤C)
    (hcos : Real.cos (Real.pi*(hi-lo))≤C)
    (hgate : r^2<1+b^2-2*b*C) :
    b<length p :=
  radius_gt_of_quadratic (two_anchor_quadratic hspan hlo hhi) hb hbC hcos hgate

end
end DiskCovering.N23.Lower.Geometry.TwoAnchorRadial

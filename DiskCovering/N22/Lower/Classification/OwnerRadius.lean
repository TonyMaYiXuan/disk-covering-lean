module

public import DiskCovering.N22.Lower.Classification.MarkedBoundary
public import DiskCovering.N22.Lower.Residual.RadialCalculus
public import DiskCovering.Geometry.Circle.ArcOwnerRadius
public import DiskCovering.Geometry.Basic.CoverStability

@[expose] public section

/-!
The scalar variable T is a theorem about each physical boundary owner.
It is obtained from that owner's two actual arc endpoints at the fixed U.
The marked restriction T ≤ 3 is also derived from a genuine common face
with an origin-covering center; it is not a freely supplied interval.
-/

namespace DiskCovering.N22.Classification

open UnitDiskVoronoi
noncomputable section

namespace StrictVoronoiCover

variable (D : StrictVoronoiCover)

theorem rho_lt_U : D.rho < Residual.U := by
  have h := D.rho_lt.trans radius_lt_U
  norm_num [Residual.U] at h ⊢
  exact h

theorem pin_rods_U (k : Fin D.B) :
    sqDist (boundaryPoint (D.boundary.turns k.castSucc))
        (D.center (D.boundary.owner k)) ≤ Residual.U^2 ∧
    sqDist (boundaryPoint (D.boundary.turns k.succ))
        (D.center (D.boundary.owner k)) ≤ Residual.U^2 := by
  have hs : D.rho^2 ≤ Residual.U^2 := by
    nlinarith [D.radius_nonneg, D.rho_lt_U]
  exact ⟨(D.anchor_rods k).1.trans hs, (D.anchor_rods k).2.trans hs⟩

theorem ownerDistance_le_length (k : Fin D.B) :
    Residual.ownerDistance (D.arc k) ≤
      length (D.center (D.boundary.owner k)) / Residual.U := by
  have hp := D.pin_rods_U k
  have h := ArcOwnerRadius.owner_length_of_endpoints hp.1 hp.2
  apply (div_le_div_iff_of_pos_right (by norm_num [Residual.U] : 0 < Residual.U)).2
  exact h

theorem ownerDistance_mul_le_length (k : Fin D.B) :
    Residual.U * Residual.ownerDistance (D.arc k) ≤
      length (D.center (D.boundary.owner k)) := by
  have h := D.ownerDistance_le_length k
  have hu : 0 < Residual.U := by norm_num [Residual.U]
  have hh := (le_div_iff₀ hu).1 h
  nlinarith

theorem ownerDistance_ge_five_halves (k : Fin D.B) :
    5/2 ≤ Residual.ownerDistance (D.arc k) := by
  have hs0 : 0 ≤ Real.sin (Real.pi*D.arc k) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · exact mul_nonneg Real.pi_pos.le (D.arc_pos k).le
    · have hh := D.halfArc_lt_pi_div_six k
      rw [D.halfArc_eq_pi_mul] at hh
      linarith [Real.pi_pos]
  have hs : Real.sin (Real.pi*D.arc k) ≤ Residual.U := by
    have hh := D.halfArc_sine_le k
    rw [D.halfArc_eq_pi_mul] at hh
    exact hh.trans D.rho_lt_U.le
  have hc : 0 ≤ Real.cos (Real.pi*D.arc k) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · nlinarith [(D.arc_pos k).le, Real.pi_pos]
    · have hh := D.halfArc_lt_pi_div_six k
      rw [D.halfArc_eq_pi_mul] at hh
      linarith [Real.pi_pos]
  apply Residual.RadialCalculus.radial_lower
      (by norm_num [Residual.U]) (by norm_num [Residual.U]) hc
  nlinarith [show 0 < Residual.U by norm_num [Residual.U]]

/-- The sharper lower bound needed by the marked two-face lens. -/
theorem ownerDistance_ge_eleven_quarters (k : Fin D.B) :
    11/4 ≤ Residual.ownerDistance (D.arc k) := by
  let s := Real.sin (Real.pi*D.arc k)
  let c := Real.cos (Real.pi*D.arc k)
  let q := Real.sqrt (Residual.U^2-s^2)
  have hu : 0 < Residual.U := by norm_num [Residual.U]
  have hu' : Residual.U ≤ 4/15 := by norm_num [Residual.U]
  have hs0 : 0 ≤ s := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · exact mul_nonneg Real.pi_pos.le (D.arc_pos k).le
    · have hh := D.halfArc_lt_pi_div_six k
      rw [D.halfArc_eq_pi_mul] at hh
      linarith [Real.pi_pos]
  have hs : s ≤ Residual.U := by
    have hh := D.halfArc_sine_le k
    rw [D.halfArc_eq_pi_mul] at hh
    exact hh.trans D.rho_lt_U.le
  have hc : 0 ≤ c := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · nlinarith [(D.arc_pos k).le, Real.pi_pos]
    · have hh := D.halfArc_lt_pi_div_six k
      rw [D.halfArc_eq_pi_mul] at hh
      linarith [Real.pi_pos]
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q^2=Residual.U^2-s^2 := Real.sq_sqrt (by nlinarith)
  have hqle : q ≤ Residual.U := by nlinarith [sq_nonneg s]
  have hcircle : s^2+c^2=1 := Real.sin_sq_add_cos_sq _
  have hprod : 0 ≤ (1-Residual.U)*(Residual.U-q) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr hqle)
  have hgap : 1-Residual.U ≤ c-q := by nlinarith
  change 11/4 ≤ (c-q)/Residual.U
  apply (le_div_iff₀ hu).2
  linarith

theorem owner_length_gt_two_U (k : Fin D.B) :
    2*Residual.U < length (D.center (D.boundary.owner k)) := by
  have hm := D.ownerDistance_mul_le_length k
  have ht := D.ownerDistance_ge_five_halves k
  have hu : 0 < Residual.U := by norm_num [Residual.U]
  nlinarith

theorem witness_rod_U (f : D.Face) {j : Fin D.m} (hj : j ∈ f.val) :
    sqDist (D.witness f) (D.center j) ≤ Residual.U^2 := by
  have h := D.witness_rods f hj
  nlinarith [D.radius_nonneg, D.rho_lt_U]

/-- The T ≤ 3 condition uses the same origin-covering site and the same
true face witness.  No collinearity or symmetry of the sites is assumed. -/
theorem ownerDistance_le_three_of_origin_face
    (k : Fin D.B) (f : D.Face) (central : Fin D.m)
    (ho : D.boundary.owner k ∈ f.val) (hc : central ∈ f.val)
    (hcentral : sqNorm (D.center central) ≤ D.rho^2) :
    Residual.ownerDistance (D.arc k) ≤ 3 := by
  have hu : 0 < Residual.U := by norm_num [Residual.U]
  have hcentralU : length (D.center central) ≤ Residual.U := by
    apply length_le_of_sq_le hu.le
    nlinarith [D.radius_nonneg, D.rho_lt_U]
  have hco : length (vsub (D.witness f) (D.center central)) ≤ Residual.U :=
    length_le_of_sq_le hu.le (D.witness_rod_U f hc)
  have hoo : length (vsub (D.witness f) (D.center (D.boundary.owner k))) ≤
      Residual.U := length_le_of_sq_le hu.le (D.witness_rod_U f ho)
  have hq := length_vsub_triangle (D.witness f) (D.center central) (0,0)
  have hoq := length_vsub_triangle (D.center (D.boundary.owner k))
    (D.witness f) (0,0)
  simp only [TwoLayerBoundaryCount.length_vsub_zero] at hq hoq
  have hswap := length_vsub_swap (D.center (D.boundary.owner k)) (D.witness f)
  have hnorm : length (D.center (D.boundary.owner k)) ≤ 3*Residual.U := by
    rw [hswap] at hoq
    linarith
  have hm := D.ownerDistance_mul_le_length k
  nlinarith

end StrictVoronoiCover
end
end DiskCovering.N22.Classification

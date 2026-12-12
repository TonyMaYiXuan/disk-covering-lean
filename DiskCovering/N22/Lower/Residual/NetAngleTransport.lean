module

public import DiskCovering.Geometry.Rod.AngularHolonomy
public import DiskCovering.Geometry.Rod.AngularSegment
public import DiskCovering.Geometry.Wheel.RelativeLiftAngle

@[expose] public section

/-!
Signed increments through a common disk avoiding the origin.

All points use one genuine half-plane lift about the same actual center.
The two increments through a marked intermediate point therefore telescope;
the intermediate endpoint contributes neither a second angle nor a second
radial resource.  This is a net-angle statement, not a claim about the union
of two directional footprints.
-/

namespace DiskCovering.N22.Lower.Residual.NetAngleTransport
open Geometry.Basic (cross dot length)

open Geometry.Basic.VectorAngle Geometry.Wheel.RelativeBoundaryAngle Geometry.Rod.AngularSegment Geometry.Rod.AngularHolonomy
open Geometry.Wheel.RelativeLiftAngle Geometry.Wheel.PolarChordDistance
noncomputable section

theorem angle_eq_abs_difference {p q : Point} {a : ℝ}
    (hp : 0 < dot (unitPoint a) p) (hq : 0 < dot (unitPoint a) q) :
    angle p q=|angleLift q a-angleLift p a| := by
  have hp0 := length_pos_of_projection hp
  have hq0 := length_pos_of_projection hq
  have hpw := lift_open_window hp
  have hqw := lift_open_window hq
  have hbound : |angleLift q a-angleLift p a| ≤ Real.pi := by
    apply abs_le.mpr
    constructor <;> linarith [hpw.1,hpw.2,hqw.1,hqw.2]
  have hdot : dot p q=length p*length q*
      Real.cos (angleLift q a-angleLift p a) := by
    conv_lhs => rw [angleLift_represents hp,angleLift_represents hq,dot_polarPoint]
  have hquot : dot p q/(length p*length q)=
      Real.cos (angleLift q a-angleLift p a) := by
    rw [hdot]
    field_simp [hp0.ne',hq0.ne']
  have hcos : Real.cos (angleLift q a-angleLift p a)=
      Real.cos |angleLift q a-angleLift p a| := by
    by_cases h : 0 ≤ angleLift q a-angleLift p a
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h),Real.cos_neg]
  unfold angle
  rw [hquot,hcos,Real.arccos_cos (abs_nonneg _) hbound]

/-- On a common forward half-plane there is no branch-cut jump, including
the collinear case: the source definition assigns that case zero. -/
theorem signedAngle_eq_difference {p q : Point} {a : ℝ}
    (hp : 0 < dot (unitPoint a) p) (hq : 0 < dot (unitPoint a) q) :
    signedAngle p q=angleLift q a-angleLift p a := by
  have ha := angle_eq_abs_difference hp hq
  have hswap : cross q p = -cross p q := by dsimp [cross]; ring
  rcases lt_trichotomy (cross p q) 0 with hn | hz | hpq
  · have hqp : 0 ≤ cross q p := by rw [hswap]; linarith
    have horder := lift_le_of_cross_nonneg hq hp hqp
    rw [signedAngle_of_neg hn,ha,abs_of_nonpos (sub_nonpos.mpr horder)]
    ring
  · have horder := lift_le_of_cross_nonneg hp hq hz.ge
    have hreverse := lift_le_of_cross_nonneg hq hp (by rw [hswap,hz]; norm_num)
    have heq : angleLift p a=angleLift q a := le_antisymm horder hreverse
    simp [signedAngle,hz,heq]
  · have horder := lift_le_of_cross_nonneg hp hq hpq.le
    rw [signedAngle_of_pos hpq,ha,abs_of_nonneg (sub_nonneg.mpr horder)]

theorem two_step_cancel {p q s : Point} {a : ℝ}
    (hp : 0 < dot (unitPoint a) p)
    (hq : 0 < dot (unitPoint a) q)
    (hs : 0 < dot (unitPoint a) s) :
    signedAngle p q+signedAngle q s=signedAngle p s := by
  rw [signedAngle_eq_difference hp hq,signedAngle_eq_difference hq hs,
    signedAngle_eq_difference hp hs]
  ring

theorem two_step_le_endpoints {O p q s : Point}
    (hO : 0 < length O)
    (hp : 0 < dot (unitPoint (Geometry.CentralPatch.DiskRayCone.phase O)) p)
    (hq : 0 < dot (unitPoint (Geometry.CentralPatch.DiskRayCone.phase O)) q)
    (hs : 0 < dot (unitPoint (Geometry.CentralPatch.DiskRayCone.phase O)) s) :
    signedAngle p q+signedAngle q s ≤ angle O p+angle O s := by
  rw [signedAngle_eq_difference hp hq,signedAngle_eq_difference hq hs,
    angle_eq_abs_lift hO hp,angle_eq_abs_lift hO hs]
  have hleft := neg_le_abs (angleLift p (Geometry.CentralPatch.DiskRayCone.phase O)-Geometry.CentralPatch.DiskRayCone.phase O)
  have hright := le_abs_self (angleLift s (Geometry.CentralPatch.DiskRayCone.phase O)-Geometry.CentralPatch.DiskRayCone.phase O)
  linarith

/-- The three points and the two traversed edges use the same physical
disk.  No assumption about the sign of either individual increment occurs. -/
theorem two_step_disk_le {O p q s : Point} {R : ℝ}
    (hR : 0 ≤ R) (hO : R < length O)
    (hp : sqDist p O ≤ R^2) (hq : sqDist q O ≤ R^2)
    (hs : sqDist s O ≤ R^2) :
    signedAngle p q+signedAngle q s ≤ angle O p+angle O s :=
  two_step_le_endpoints (hR.trans_lt hO)
    (projection_pos_of_disk hR hO hp) (projection_pos_of_disk hR hO hq)
    (projection_pos_of_disk hR hO hs)

theorem two_step_disk_div_pi {O p q s : Point} {R : ℝ}
    (hR : 0 ≤ R) (hO : R < length O)
    (hp : sqDist p O ≤ R^2) (hq : sqDist q O ≤ R^2)
    (hs : sqDist s O ≤ R^2) :
    (signedAngle p q+signedAngle q s)/(2*Real.pi) ≤
      (angle O p/Real.pi+angle O s/Real.pi)/2 := by
  have h := div_le_div_of_nonneg_right (two_step_disk_le hR hO hp hq hs)
    (show 0 ≤ 2*Real.pi by positivity)
  convert h using 1
  field_simp

end
end DiskCovering.N22.Lower.Residual.NetAngleTransport

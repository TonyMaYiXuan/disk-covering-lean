module

public import DiskCovering.Geometry.Radial.BoundaryDirectionCap
public import DiskCovering.Geometry.Wheel.WheelTriangleGeometry

@[expose] public section

/-!
An explicit compatible polar-angle lift near a real
unit-circle boundary point. Euclidean length is the existing sqrt(sqNorm).

For q=(cos Q,sin Q), positive dot(q,p) selects the small arcsine branch:
  lift(p,Q)=Q+asin(cross(q,p)/length(p)).
Actual distance <1 supplies that positive dot product. Consequently the lift
represents p, obeys the sharp asin(2r) directional cap, is unique in the
closed half-turn window, and increases by 2*pi when Q does. There is no
integer rounding oracle or an assumed global ordering of residual angles.
-/

namespace DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
open DiskCovering.Geometry.Basic (cross dot dot_comm dot_le_length_mul length length_nonneg length_sq sqDist_eq sqNorm sqNorm_nonneg)

open DiskCovering.Geometry.Wheel.PolarChordDistance Radial.BoundaryDirectionCap
noncomputable section

def unitPoint (Q : ℝ) : Point := polarPoint 1 Q

def relativeSine (p : Point) (Q : ℝ) : ℝ := cross (unitPoint Q) p / length p

def angleLift (p : Point) (Q : ℝ) : ℝ := Q + Real.arcsin (relativeSine p Q)

theorem unitPoint_sqNorm (Q : ℝ) : sqNorm (unitPoint Q) = 1 := by
  simpa [unitPoint] using sqNorm_polarPoint 1 Q

theorem unitPoint_length (Q : ℝ) : length (unitPoint Q) = 1 := by
  unfold length
  rw [unitPoint_sqNorm]
  norm_num

theorem frame_identity (p : Point) (Q : ℝ) :
    (cross (unitPoint Q) p) ^ 2 + (dot (unitPoint Q) p) ^ 2 = (length p) ^ 2 := by
  have h := DiskCovering.Geometry.Wheel.WheelTriangleGeometry.cross_sq_add_dot_sq (unitPoint Q) p
  rw [unitPoint_sqNorm, one_mul, ← length_sq] at h
  exact h

theorem projection_pos_of_close {p : Point} {Q r : ℝ}
    (hr0 : 0 ≤ r) (hrhalf : r < 1/2)
    (hd : sqDist p (unitPoint Q) ≤ 4 * r ^ 2) :
    0 < dot (unitPoint Q) p := by
  have hid : sqDist p (unitPoint Q) = sqNorm p + 1 - 2 * dot (unitPoint Q) p := by
    rw [sqDist_eq, unitPoint_sqNorm, dot_comm p (unitPoint Q)]
  have hrsmall : 4 * r ^ 2 < 1 := by
    have h := mul_pos (show 0 < 1-2*r by linarith) (show 0 < 1+2*r by linarith)
    nlinarith [h]
  nlinarith [hid, hd, sqNorm_nonneg p, hrsmall]

theorem length_pos_of_projection {p : Point} {Q : ℝ}
    (hp : 0 < dot (unitPoint Q) p) : 0 < length p := by
  have h := dot_le_length_mul (unitPoint Q) p
  rw [unitPoint_length, one_mul] at h
  exact hp.trans_le h

theorem relativeSine_mem {p : Point} {Q : ℝ}
    (hR : 0 < length p) : relativeSine p Q ∈ Set.Icc (-1 : ℝ) 1 := by
  have hframe := frame_identity p Q
  have hd0 := sq_nonneg (dot (unitPoint Q) p)
  have hbound : -length p ≤ cross (unitPoint Q) p ∧
      cross (unitPoint Q) p ≤ length p := by
    constructor <;> nlinarith [hframe, hd0]
  unfold relativeSine
  constructor
  · exact (le_div_iff₀ hR).2 (by nlinarith [hbound.1])
  · exact (div_le_iff₀ hR).2 (by nlinarith [hbound.2])

theorem relative_sin {p : Point} {Q : ℝ} (hR : 0 < length p) :
    Real.sin (Real.arcsin (relativeSine p Q)) = cross (unitPoint Q) p / length p := by
  exact Real.sin_arcsin (relativeSine_mem hR).1 (relativeSine_mem hR).2

theorem relative_cos {p : Point} {Q : ℝ}
    (hp : 0 < dot (unitPoint Q) p) :
    Real.cos (Real.arcsin (relativeSine p Q)) = dot (unitPoint Q) p / length p := by
  have hR := length_pos_of_projection hp
  have hRne : length p ≠ 0 := ne_of_gt hR
  have hframe := frame_identity p Q
  have hnormalized : (cross (unitPoint Q) p / length p) ^ 2 +
      (dot (unitPoint Q) p / length p) ^ 2 = 1 := by
    field_simp [hRne]
    exact hframe
  have hcirc := Real.sin_sq_add_cos_sq (Real.arcsin (relativeSine p Q))
  rw [relative_sin hR] at hcirc
  have hc0 := Real.cos_arcsin_nonneg (relativeSine p Q)
  have hu0 : 0 < dot (unitPoint Q) p / length p := div_pos hp hR
  nlinarith [hnormalized, hcirc, hc0, hu0]

theorem angleLift_represents {p : Point} {Q : ℝ}
    (hp : 0 < dot (unitPoint Q) p) :
    p = polarPoint (length p) (angleLift p Q) := by
  have hR := length_pos_of_projection hp
  have hRne : length p ≠ 0 := ne_of_gt hR
  have hs := relative_sin (Q := Q) hR
  have hc := relative_cos hp
  apply Prod.ext
  · dsimp [polarPoint, angleLift]
    rw [Real.cos_add, hs, hc]
    field_simp [hRne]
    dsimp [dot, cross, unitPoint, polarPoint]
    have hcircle := congrArg (fun z : ℝ => p.1 * z) (Real.cos_sq_add_sin_sq Q)
    nlinarith [hcircle]
  · dsimp [polarPoint, angleLift]
    rw [Real.sin_add, hs, hc]
    field_simp [hRne]
    dsimp [dot, cross, unitPoint, polarPoint]
    have hcircle := congrArg (fun z : ℝ => p.2 * z) (Real.cos_sq_add_sin_sq Q)
    nlinarith [hcircle]

theorem angleLift_mem (p : Point) (Q : ℝ) :
    angleLift p Q - Q ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
  simpa [angleLift] using Real.arcsin_mem_Icc (relativeSine p Q)

theorem angleLift_cap {p : Point} {Q r : ℝ}
    (hr0 : 0 ≤ r) (hrhalf : r < 1/2)
    (hd : sqDist p (unitPoint Q) ≤ 4 * r ^ 2) :
    |angleLift p Q - Q| ≤ Real.arcsin (2*r) := by
  have hproj := projection_pos_of_close hr0 hrhalf hd
  have hp := angleLift_represents hproj
  have he := angleLift_mem p Q
  have hcos : Real.cos (angleLift p Q - Q) = Real.cos (Q - angleLift p Q) := by
    rw [show angleLift p Q - Q = -(Q-angleLift p Q) by ring, Real.cos_neg]
  exact angle_abs_le_arcsin_two_mul hp rfl hcos (length_nonneg p) hr0 hrhalf
    ⟨by linarith [he.1, Real.pi_pos], by linarith [he.2, Real.pi_pos]⟩ hd

theorem cross_unit_polar (R Q phi : ℝ) :
    cross (unitPoint Q) (polarPoint R phi) = R * Real.sin (phi-Q) := by
  unfold cross unitPoint polarPoint
  rw [Real.sin_sub]
  ring

/-- The selected representative is unique in the principal half-turn window.
The sharper asin(2r) window is a subset because r<1/2. -/
theorem angleLift_unique {p : Point} {Q phi : ℝ}
    (hR : 0 < length p)
    (hp : p = polarPoint (length p) phi)
    (hphi : phi-Q ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2)) :
    phi = angleLift p Q := by
  have hcross := congrArg (fun z : Point => cross (unitPoint Q) z) hp
  rw [cross_unit_polar] at hcross
  have hs : Real.sin (phi-Q) = relativeSine p Q := by
    unfold relativeSine
    apply (eq_div_iff (ne_of_gt hR)).2
    nlinarith [hcross]
  have h := congrArg Real.arcsin hs
  rw [Real.arcsin_sin hphi.1 hphi.2] at h
  unfold angleLift
  linarith

theorem unitPoint_add_two_pi (Q : ℝ) : unitPoint (Q+2*Real.pi) = unitPoint Q := by
  apply Prod.ext <;> simp [unitPoint, polarPoint, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Period compatibility is an exact identity of the explicit selection. -/
theorem angleLift_add_two_pi (p : Point) (Q : ℝ) :
    angleLift p (Q+2*Real.pi) = angleLift p Q + 2*Real.pi := by
  unfold angleLift relativeSine
  rw [unitPoint_add_two_pi]
  ring

end
end DiskCovering.Geometry.Wheel.RelativeBoundaryAngle

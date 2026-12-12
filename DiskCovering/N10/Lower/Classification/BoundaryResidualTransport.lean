module

public import DiskCovering.N10.Lower.Classification.BoundaryAngleTransport
public import DiskCovering.Geometry.Wheel.RelativeBoundaryAngle

@[expose] public section

/-!
The compatible residual-angle lifts are now constructed
from actual points and three actual point-to-boundary distance bounds.

The input contains no angles of residual points, no directional cap, no
step-three/step-four angle conclusion, and no separated-distance conclusion.
The explicit angleLift selects the representative near each actual boundary
point. Period compatibility is proved from the point/boundary periodicity.

The remaining geometric inputs are (i) extracting the periodic residual
points and legitimate boundary cuts from an arbitrary eight-outer cover, and
(ii) the pointwise h bound from the two-circle geometric maximization.
-/

namespace DiskCovering.N10.Lower.Classification.BoundaryResidualTransport
open Root (radius radius_coarse_bounds)
open Geometry.Basic (length length_nonneg)

open DiskCovering.N10.Lower.Classification.ScalarGates Geometry.Wheel.TwoDiskArcCalculus Geometry.Wheel.PolarChordDistance Geometry.Wheel.RelativeBoundaryAngle
open Inner.TwoInnerObstruction DiskCovering.N10.Lower.Classification.BoundaryAngleTransport
noncomputable section

structure Input where
  point : ℤ → Point
  boundary : ℤ → ℝ
  point_period : ∀ z : ℤ, point (z+8) = point z
  boundary_period : ∀ z : ℤ, boundary (z+8) = boundary z + 2*Real.pi
  gap_nonneg : ∀ z : ℤ, 0 ≤ boundary (z+1)-boundary z
  gap_cap : ∀ z : ℤ, boundary (z+1)-boundary z ≤ 2*a
  close_central : ∀ z : ℤ,
    sqDist (point z) (unitPoint (boundary z)) ≤ 4*radius^2
  close_previous : ∀ z : ℤ,
    sqDist (point z) (unitPoint (boundary (z-1))) ≤ 4*radius^2
  close_next : ∀ z : ℤ,
    sqDist (point z) (unitPoint (boundary (z+1))) ≤ 4*radius^2

private theorem radius_pos : 0 < radius := by linarith [radius_coarse_bounds.1]

private theorem a_nonneg : 0 ≤ a := by
  unfold a
  exact Real.arcsin_nonneg.2 radius_pos.le

theorem local_window_lt_pi : b + 2*a < Real.pi := by
  have h := DiskCovering.N10.Lower.Classification.ScalarGates.eight_outer_no_triple
  linarith [a_nonneg]

theorem b_lt_half_pi : b < Real.pi/2 := by
  unfold b
  exact Real.arcsin_lt_pi_div_two.2 (by linarith [radius_coarse_bounds.2])

def data (S : Input) : Data where
  point i := S.point (i.val : ℤ)
  radial i := length (S.point (i.val : ℤ))
  angle i := angleLift (S.point (i.val : ℤ)) (S.boundary (i.val : ℤ))
  gap i := S.boundary ((i.val : ℤ)+1)-S.boundary (i.val : ℤ)

theorem central_cap (S : Input) (z : ℤ) :
    |angleLift (S.point z) (S.boundary z)-S.boundary z| ≤ b := by
  exact angleLift_cap radius_pos.le radius_coarse_bounds.2 (S.close_central z)

theorem previous_principal_range (S : Input) (z : ℤ) :
    angleLift (S.point z) (S.boundary z)-S.boundary (z-1) ∈
      Set.Icc (-Real.pi) Real.pi := by
  have hc := _root_.abs_le.mp (central_cap S z)
  have hg0 := S.gap_nonneg (z-1)
  have hgc := S.gap_cap (z-1)
  rw [show z-1+1=z by ring] at hg0 hgc
  have hw := local_window_lt_pi
  constructor <;> linarith [hc.1, hc.2, a_nonneg]

theorem next_principal_range (S : Input) (z : ℤ) :
    angleLift (S.point z) (S.boundary z)-S.boundary (z+1) ∈
      Set.Icc (-Real.pi) Real.pi := by
  have hc := _root_.abs_le.mp (central_cap S z)
  have hg0 := S.gap_nonneg z
  have hgc := S.gap_cap z
  have hw := local_window_lt_pi
  constructor <;> linarith [hc.1, hc.2, a_nonneg]

theorem previous_cap (S : Input) (z : ℤ) :
    |angleLift (S.point z) (S.boundary z)-S.boundary (z-1)| ≤ b := by
  have hp := angleLift_represents
    (projection_pos_of_close radius_pos.le radius_coarse_bounds.2 (S.close_central z))
  have hcos : Real.cos (angleLift (S.point z) (S.boundary z)-S.boundary (z-1)) =
      Real.cos (S.boundary (z-1)-angleLift (S.point z) (S.boundary z)) := by
    rw [show angleLift (S.point z) (S.boundary z)-S.boundary (z-1) =
      -(S.boundary (z-1)-angleLift (S.point z) (S.boundary z)) by ring, Real.cos_neg]
  exact Geometry.Radial.BoundaryDirectionCap.angle_abs_le_arcsin_two_mul hp rfl hcos
    (length_nonneg _) radius_pos.le radius_coarse_bounds.2 (previous_principal_range S z)
    (S.close_previous z)

theorem next_cap (S : Input) (z : ℤ) :
    |angleLift (S.point z) (S.boundary z)-S.boundary (z+1)| ≤ b := by
  have hp := angleLift_represents
    (projection_pos_of_close radius_pos.le radius_coarse_bounds.2 (S.close_central z))
  have hcos : Real.cos (angleLift (S.point z) (S.boundary z)-S.boundary (z+1)) =
      Real.cos (S.boundary (z+1)-angleLift (S.point z) (S.boundary z)) := by
    rw [show angleLift (S.point z) (S.boundary z)-S.boundary (z+1) =
      -(S.boundary (z+1)-angleLift (S.point z) (S.boundary z)) by ring, Real.cos_neg]
  exact Geometry.Radial.BoundaryDirectionCap.angle_abs_le_arcsin_two_mul hp rfl hcos
    (length_nonneg _) radius_pos.le radius_coarse_bounds.2 (next_principal_range S z)
    (S.close_next z)

/-- The directional representatives are constructed; their period is an
identity of the explicit relative-angle formula. -/
def localLift (S : Input) : LocalLift (data S) where
  boundary := S.boundary
  residual z := angleLift (S.point z) (S.boundary z)
  boundary_period := S.boundary_period
  residual_period z := by
    rw [S.point_period z, S.boundary_period z, angleLift_add_two_pi]
  angle_eq _ := rfl
  gap_eq _ := rfl
  gap_nonneg := S.gap_nonneg
  gap_cap := S.gap_cap
  local_left := previous_cap S
  local_right := next_cap S

theorem selected_angle_unique (S : Input) (z : ℤ) {phi : ℝ}
    (hp : S.point z = polarPoint (length (S.point z)) phi)
    (hcap : |phi-S.boundary z| ≤ b) :
    phi = angleLift (S.point z) (S.boundary z) := by
  have hR := length_pos_of_projection
    (projection_pos_of_close radius_pos.le radius_coarse_bounds.2 (S.close_central z))
  have hw := b_lt_half_pi
  have hc := _root_.abs_le.mp hcap
  exact angleLift_unique hR hp ⟨by linarith [hc.1], by linarith [hc.2]⟩

theorem actual_pairArc (S : Input) (i : Fin 8) :
    pairArc (data S) i =
      S.boundary ((i.val : ℤ)+1)-S.boundary ((i.val : ℤ)-1) := by
  have hp := S.boundary_period (-1)
  have hp0 := S.boundary_period 0
  fin_cases i <;> norm_num [data, pairArc, advance] at *; linarith

theorem actual_polar (S : Input) (i : Fin 8) :
    (data S).point i = polarPoint ((data S).radial i) ((data S).angle i) := by
  exact angleLift_represents
    (projection_pos_of_close radius_pos.le radius_coarse_bounds.2 (S.close_central (i.val : ℤ)))

/-- All polar and angular inputs of the finite obstruction are discharged
from real boundary geometry. Only the two-circle h estimate is still supplied. -/
theorem no_two_inner_disks_from_boundary_data (S : Input)
    (hh : ∀ z : ℤ, height radius (S.boundary (z+1)-S.boundary (z-1)) ≤
      length (S.point z)) :
    ¬ ∃ centers : Fin 2 → Point,
      ∀ i : Fin 8, ∃ j : Fin 2,
        sqDist (S.point (i.val : ℤ)) (centers j) ≤ radius ^ 2 := by
  apply no_two_inner_disks_from_local_lift (data S) (localLift S)
    (fun i => length_nonneg _) (actual_polar S)
  intro i
  rw [actual_pairArc]
  exact hh (i.val : ℤ)

end
end DiskCovering.N10.Lower.Classification.BoundaryResidualTransport

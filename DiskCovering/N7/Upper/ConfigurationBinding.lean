module

public import DiskCovering.N7.Upper.Actual

@[expose] public section

/-! Exact Cartesian representation of the retained seven-center configuration. -/

namespace DiskCovering.N7.Upper
open Geometry.Basic (vsmul)

open Geometry.UnitDiskVoronoi

noncomputable section

private theorem rotate_vsmul (t a : ℝ) (p : Point) :
    rotatePoint t (vsmul a p) = vsmul a (rotatePoint t p) := by
  unfold rotatePoint vsmul
  apply Prod.ext <;> ring

private theorem centers_outer (i : Fin 6) :
    centers i.succ = vsmul (Real.sqrt 3 / 2) (boundaryPoint ((i.val : ℝ) / 6)) := by
  change rotatePoint (-(1 / 12))
    (vsmul (2 * radius * Real.cos (Real.pi / 6))
      (boundaryPoint (((i.val : ℝ) + 1 / 2) / 6))) = _
  rw [rotate_vsmul, rotatePoint_boundaryPoint]
  rw [show ((i.val : ℝ) + 1 / 2) / 6 + -(1 / 12) = (i.val : ℝ) / 6 by ring,
    Real.cos_pi_div_six]
  congr 1
  dsimp [radius, Root.radius]
  ring

private theorem center_origin : centers 0 = (0, 0) := by
  simp [centers, Geometry.Wheel.RegularWheel.centers, Geometry.Wheel.RegularWheel.withOrigin, rotatePoint]

def retainedCenters : Fin 7 → Point := ![
  (0, 0), (Real.sqrt 3 / 2, 0), (Real.sqrt 3 / 4, 3 / 4),
  (-Real.sqrt 3 / 4, 3 / 4), (-Real.sqrt 3 / 2, 0),
  (-Real.sqrt 3 / 4, -3 / 4), (Real.sqrt 3 / 4, -3 / 4)]

private theorem point_zero : boundaryPoint 0 = (1, 0) := by
  simp [boundaryPoint]

private theorem point_one : boundaryPoint (1 / 6) = (1 / 2, Real.sqrt 3 / 2) := by
  unfold boundaryPoint
  rw [show 2 * Real.pi * (1 / 6) = Real.pi / 3 by ring,
    Real.cos_pi_div_three, Real.sin_pi_div_three]

private theorem point_two : boundaryPoint (2 / 6) = (-(1 / 2), Real.sqrt 3 / 2) := by
  unfold boundaryPoint
  rw [show 2 * Real.pi * (2 / 6) = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]

private theorem point_three : boundaryPoint (3 / 6) = (-1, 0) := by
  unfold boundaryPoint
  rw [show 2 * Real.pi * (3 / 6) = Real.pi by ring, Real.cos_pi, Real.sin_pi]

private theorem point_four : boundaryPoint (4 / 6) = (-(1 / 2), -(Real.sqrt 3 / 2)) := by
  unfold boundaryPoint
  rw [show 2 * Real.pi * (4 / 6) = Real.pi / 3 + Real.pi by ring,
    Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]

private theorem point_five : boundaryPoint (5 / 6) = (1 / 2, -(Real.sqrt 3 / 2)) := by
  unfold boundaryPoint
  rw [show 2 * Real.pi * (5 / 6) = 2 * Real.pi - Real.pi / 3 by ring,
    Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]

theorem centers_eq_retained : centers = retainedCenters := by
  funext i
  have hs : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  fin_cases i
  · simpa [retainedCenters] using center_origin
  · change centers ((0 : Fin 6).succ) = _
    rw [centers_outer]
    norm_num only [Fin.val_ofNat, Fin.val_zero, Nat.reduceMod, Nat.cast_ofNat, Nat.cast_zero, zero_div]
    rw [point_zero]
    simp [retainedCenters, vsmul]
  · change centers ((1 : Fin 6).succ) = _
    rw [centers_outer]
    have hidx : (((1 : Fin 6).val : ℝ)) = (1 : ℝ) := by norm_num
    rw [hidx, point_one]
    apply Prod.ext <;> norm_num [retainedCenters, vsmul] <;> nlinarith [hs]
  · change centers ((2 : Fin 6).succ) = _
    rw [centers_outer]
    have hidx : (((2 : Fin 6).val : ℝ)) = (2 : ℝ) := by norm_num
    rw [hidx, point_two]
    apply Prod.ext <;> norm_num [retainedCenters, vsmul] <;> nlinarith [hs]
  · change centers ((3 : Fin 6).succ) = _
    rw [centers_outer]
    have hidx : (((3 : Fin 6).val : ℝ)) = (3 : ℝ) := by norm_num
    rw [hidx, point_three]
    apply Prod.ext <;> norm_num [retainedCenters, vsmul]; nlinarith [hs]
  · change centers ((4 : Fin 6).succ) = _
    rw [centers_outer]
    have hidx : (((4 : Fin 6).val : ℝ)) = (4 : ℝ) := by norm_num
    rw [hidx, point_four]
    apply Prod.ext <;> norm_num [retainedCenters, vsmul] <;> nlinarith [hs]
  · change centers ((5 : Fin 6).succ) = _
    rw [centers_outer]
    have hidx : (((5 : Fin 6).val : ℝ)) = (5 : ℝ) := by norm_num
    rw [hidx, point_five]
    apply Prod.ext <;> norm_num [retainedCenters, vsmul] <;> nlinarith [hs]

theorem retained_actual_cover : covers 7 retainedCenters radius := by
  rw [← centers_eq_retained]
  exact actual_cover

end
end DiskCovering.N7.Upper

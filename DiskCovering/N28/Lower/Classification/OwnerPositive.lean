module

public import DiskCovering.Geometry.Radial.BoundaryFaceOrientation

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.OwnerPositive
open Geometry.Basic (cross dot sqDist_eq sqNorm vsub)
open Geometry.UnitDiskVoronoi (cell_distance_le)

open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
noncomputable section

/-- Strict radial walls put both sites on the inward branch at the switch.
Their positive angular order about the origin follows for any owner count. -/
theorem switch_owner_cross {q a b : Point} {r : ℝ}
    (hq : sqNorm q = 1) (ha : sqNorm a < 1-r^2) (hb : sqNorm b < 1-r^2)
    (htie : sqDist q a = sqDist q b) (hcover : sqDist q a ≤ r^2)
    (hswitch : cross (vsub b a) q < 0) : 0 < cross a b := by
  let S := sqDist q a
  let u := 1-dot q a
  let w := 1-dot q b
  let v := cross q a
  let y := cross q b
  have frame (p : Point) : (dot q p)^2 + (cross q p)^2 = sqNorm p := by
    calc
      _ = sqNorm q * sqNorm p := by dsimp [dot,cross,sqNorm]; ring
      _ = sqNorm p := by rw [hq,one_mul]
  have hx : (1-u)*y - (1-w)*v = cross a b := by
    calc
      _ = sqNorm q * cross a b := by dsimp [u,w,v,y,sqNorm,cross,dot]; ring
      _ = _ := by rw [hq,one_mul]
  have haeq : u^2 + v^2 = S := by
    dsimp only [u,v,S]
    rw [sqDist_eq,hq]
    nlinarith only [frame a]
  have hbeq : w^2 + y^2 = S := by
    dsimp only [w,y,S]
    rw [htie,sqDist_eq,hq]
    nlinarith only [frame b]
  have hS0 : 0 ≤ S := by nlinarith only [haeq,sq_nonneg u,sq_nonneg v]
  have hSle : S ≤ r^2 := hcover
  have hua : S < u := by
    have hA : S = 1+sqNorm a-2*(1-u) := by simp [S,u,sqDist_eq,hq]
    linarith only [hA,ha,hSle]
  have hwb : S < w := by
    have hB : S = 1+sqNorm b-2*(1-w) := by rw [show S = sqDist q b from htie,sqDist_eq,hq]; simp [w]
    linarith only [hB,hb,hSle]
  have horient : v < y := by
    dsimp [v,y,cross,vsub] at hswitch ⊢
    linarith
  have hdot : u*w+v*y ≤ S := by
    nlinarith only [haeq,hbeq,sq_nonneg (u-w),sq_nonneg (v-y)]
  have hprod : (u+w)*cross a b = (y-v)*(u+w-S-(u*w+v*y)) := by
    rw [← hx]
    linear_combination (-y)*haeq + v*hbeq
  have hpositive : 0 < (u+w)*cross a b := by
    rw [hprod]
    exact mul_pos (sub_pos.mpr horient) (by linarith)
  exact pos_of_mul_pos_right hpositive (by linarith : 0 ≤ u+w)

/-- Applied at the actual switch between consecutive responsibility cells. -/
theorem cross_pos {n : ℕ} {c : Fin n → Point} {r : ℝ} (C : BoundaryCycle c)
    (hn : NormalizedCover c r) (hr : r < 1/2) (i : Fin C.count) :
    0 < cross (c (C.owner i)) (c (C.owner (C.next i))) := by
  have hs := C.switch_cells i
  exact switch_owner_cross (C.switch_unit i) (hn.radial_wall _) (hn.radial_wall _)
    (le_antisymm (hs.1.2 _) (hs.2.2 _)) (cell_distance_le hn.covering hs.1)
    (Geometry.Radial.BoundaryFaceOrientation.switch_cross_negative C hn hr i)

theorem turn_pos {n : ℕ} {c : Fin n → Point} {r : ℝ} (C : BoundaryCycle c)
    (hn : NormalizedCover c r) (hr : r < 1/2) (i : Fin C.count) :
    0 < Geometry.Basic.SignedAngle.turn (c (C.owner i)) (c (C.owner (C.next i))) := by
  have h := cross_pos C hn hr i
  rw [Geometry.Basic.SignedAngle.turn,Geometry.Basic.SignedAngle.value,ite_eq_left h.le]
  exact div_pos (Geometry.Basic.VectorAngle.angle_pos_lt_pi_of_cross_pos h).1 (by positivity)

end
end DiskCovering.N28.Lower.Classification.OwnerPositive

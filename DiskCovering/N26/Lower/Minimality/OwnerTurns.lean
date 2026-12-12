module

public import DiskCovering.Geometry.Radial.BoundaryFaceOrientation

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality
open Geometry.Basic (Rotation cross sqNorm vsub)
open Geometry.UnitDiskVoronoi (cell_distance_le)

open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open scoped BigOperators
noncomputable section

private theorem positive_cross_on_axis {a b : Point} {r : ℝ}
    (ha : sqNorm a < 1-r^2) (hb : sqNorm b < 1-r^2)
    (hnear : sqDist (1,0) a ≤ r^2)
    (heq : sqDist (1,0) a = sqDist (1,0) b) (hy : a.2 < b.2) :
    0 < cross a b := by
  let s := 1 - a.1
  let t := 1 - b.1
  let d := sqDist (1,0) a
  have h₁ : s^2 + a.2^2 = d := by dsimp [s,d,sqDist]; ring
  have h₂ : t^2 + b.2^2 = d := by
    dsimp [t,d]
    rw [heq]
    dsimp [sqDist]
    ring
  have hR : d ≤ r^2 := hnear
  have hd : 0 ≤ d := by nlinarith only [h₁, sq_nonneg s, sq_nonneg a.2]
  have hs : r^2 + d < 2*s := by
    dsimp [sqNorm] at ha
    dsimp [s] at h₁ ⊢
    nlinarith only [ha,h₁]
  have ht : r^2 + d < 2*t := by
    dsimp [sqNorm] at hb
    dsimp [t] at h₂ ⊢
    nlinarith only [hb,h₂]
  have hden : 0 < s+t := by linarith
  have hdot : s*t + a.2*b.2 ≤ d := by
    nlinarith only [h₁,h₂,sq_nonneg (s-t),sq_nonneg (a.2-b.2)]
  have hbracket : 0 < s+t-(d+s*t+a.2*b.2) := by linarith
  have hx : cross a b = (1-s)*b.2 - a.2*(1-t) := by
    dsimp [s,t,cross]
    ring
  have hid : (s+t)*cross a b=(b.2-a.2)*(s+t-(d+s*t+a.2*b.2)) := by
    rw [hx]
    linear_combination -b.2 * h₁ + a.2 * h₂
  have hprod : 0 < (s+t)*cross a b := by
    rw [hid]
    exact mul_pos (sub_pos.mpr hy) hbracket
  exact pos_of_mul_pos_right hprod hden.le

/-- Every consecutive pair of original owner centers has positive cross product. -/
theorem owner_cross_positive {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c r) (hr : r < 1/2)
    (i : Fin C.count) :
    0 < cross (c (C.owner i)) (c (C.owner (C.next i))) := by
  let a := c (C.owner i)
  let b := c (C.owner (C.next i))
  let q := C.switch i
  have hq : sqNorm q = 1 := C.switch_unit i
  have hqpos : 0 < sqNorm q := by rw [hq]; norm_num
  let T := Geometry.Basic.Rotation.align q hqpos
  have haxis : T.apply q = (1,0) := by
    simpa only [T,hq,Real.sqrt_one] using Geometry.Basic.Rotation.align_axis q hqpos
  have hcell := C.switch_cells i
  have heq : sqDist q a = sqDist q b :=
    le_antisymm (hcell.1.2 _) (hcell.2.2 _)
  have hneg : cross (vsub b a) q < 0 :=
    Geometry.Radial.BoundaryFaceOrientation.switch_cross_negative C h hr i
  have hsub : T.apply (vsub b a) = vsub (T.apply b) (T.apply a) := by
    apply Prod.ext <;> dsimp [Geometry.Basic.Rotation.apply,vsub] <;> ring
  rw [← Geometry.Basic.SignedAngle.rotation_cross T (vsub b a) q,hsub,haxis] at hneg
  have hy : (T.apply a).2 < (T.apply b).2 := by
    change ((T.apply b).1 - (T.apply a).1)*0 -
      ((T.apply b).2 - (T.apply a).2)*1 < 0 at hneg
    linarith
  change 0 < cross a b
  rw [← Geometry.Basic.SignedAngle.rotation_cross T a b]
  apply positive_cross_on_axis (r := r)
  · rw [T.sqNorm_apply]; exact h.radial_wall _
  · rw [T.sqNorm_apply]; exact h.radial_wall _
  · rw [← haxis,T.sqDist_apply]
    exact cell_distance_le h.covering hcell.1
  · rw [← haxis,T.sqDist_apply,T.sqDist_apply]
    exact heq
  · exact hy

/-- Both the pointwise sign and one complete turn refer to the same actual edge list. -/
theorem positive_owner_turns {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c r) (hr : r < 1/2) :
    (∀ i, 0 < Geometry.Basic.SignedAngle.turn (c (C.owner i)) (c (C.owner (C.next i)))) ∧
    (∑ i, Geometry.Basic.SignedAngle.turn (c (C.owner i)) (c (C.owner (C.next i)))) = 1 := by
  refine ⟨?_, Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one C h hr⟩
  intro i
  have hx := owner_cross_positive C h hr i
  unfold Geometry.Basic.SignedAngle.turn Geometry.Basic.SignedAngle.value
  rw [ite_eq_left hx.le]
  exact div_pos (Geometry.Basic.VectorAngle.angle_pos_lt_pi_of_cross_pos hx).1 (by positivity)

end
end DiskCovering.N26.Lower.Minimality

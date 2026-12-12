module

public import DiskCovering.N16.Lower.Classification.CommonAnchor

@[expose] public section

/-! A uniform signed-angle bound from a real supported face. -/

set_option maxHeartbeats 0

namespace DiskCovering.N16.Lower.Classification
open Root (exactRoot)
open Geometry.Basic (length length_vsub_swap)

open DiskCovering.N16.Root

open scoped RealInnerProductSpace
open DiskCovering
open DiskCovering.N16.Lower.Classification.Model
open InnerProductGeometry

noncomputable section

private theorem twoCore_face_sine_bound :
    (37/46 : ℝ) < Real.sin (3*Real.pi/10) := by
  have hangle : 3*Real.pi/10 = Real.pi/2 - Real.pi/5 := by ring
  rw [hangle, Real.sin_pi_div_two_sub, Real.cos_pi_div_five]
  have hsqrt : (51/23 : ℝ) < Real.sqrt 5 := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    have hp := Real.sqrt_nonneg 5
    nlinarith
  nlinarith

/-- Any two nonzero real sites sharing a face with a boundary owner have
    principal signed increment of absolute value strictly below 3π/5. -/
theorem twoCore_face_edge_sharp (ρ : ℝ) (s : TwoCoreInput ρ)
    (i : Fin s.B) (v w : Fin 16) (h : Fin s.faces.length)
    (hi : i.val ∈ faceVertices (s.faces.get h))
    (hv : v.val ∈ faceVertices (s.faces.get h))
    (hw : w.val ∈ faceVertices (s.faces.get h))
    (hv0 : s.centers v ≠ (0,0)) (hw0 : s.centers w ≠ (0,0)) :
    |signedIncrement (s.centers v) (s.centers w)| < 3*Real.pi/5 := by
  let owner : Fin 16 := ⟨i.val, lt_of_lt_of_le i.isLt s.boundary_le⟩
  let q := pointComplex (circlePoint (s.boundary.angle ⟨i.val, by omega⟩))
  let b := pointComplex (s.centers owner)
  let p := pointComplex (s.witness h)
  let x := pointComplex (s.centers v)
  let y := pointComplex (s.centers w)
  have hq : ‖q‖ = 1 := pointComplex_circle_norm _
  have hqb : ‖q-b‖ ≤ ρ := by
    dsimp [q,b,owner]
    rw [pointComplex_sub, pointComplex_norm]
    exact s.boundary.left_rod i
  have hpb : ‖p-b‖ ≤ ρ := by
    dsimp [p,b]
    rw [pointComplex_sub, pointComplex_norm]
    exact s.witness_rods h owner hi
  have hx : ‖x-p‖ ≤ ρ := by
    dsimp [x,p]
    rw [pointComplex_sub, pointComplex_norm, length_vsub_swap]
    exact s.witness_rods h v hv
  have hy : ‖y-p‖ ≤ ρ := by
    dsimp [y,p]
    rw [pointComplex_sub, pointComplex_norm, length_vsub_swap]
    exact s.witness_rods h w hw
  have hqp : ‖q-p‖ ≤ 2*ρ := by
    have ht := norm_add_le (q-b) (b-p)
    have he : q-b+(b-p) = q-p := by ring
    have hbp : ‖b-p‖ ≤ ρ := by simpa only [norm_sub_rev] using hpb
    rw [he] at ht
    linarith
  have hp : 1-2*ρ ≤ ‖p‖ := by
    have ht := norm_add_le p (q-p)
    have he : p+(q-p) = q := by ring
    rw [he] at ht
    linarith
  have hr : ρ ≤ 37/120 := by
    have hf := Root.exactRoot.radius_lt_force_upper
    have hn : (30821980189863 : ℝ)/10^14 < 37/120 := by norm_num
    exact le_of_lt (s.radius_lt.trans (hf.trans hn))
  have hp0 : 0 < ‖p‖ := by nlinarith [s.radius_nonneg]
  have hpr : ρ < ‖p‖ := by nlinarith [s.radius_nonneg]
  have hratio : ρ ≤ (37/46 : ℝ)*‖p‖ := by nlinarith
  have hsin := twoCore_face_sine_bound
  have hsin0 : 0 ≤ Real.sin (3*Real.pi/10) := by linarith
  have hsq : (37/46 : ℝ)^2 < (Real.sin (3*Real.pi/10))^2 := by nlinarith
  have hprod := mul_lt_mul_of_pos_left hsq (sq_pos_of_pos hp0)
  have hmargin : ρ^2 < ‖p‖^2 * (Real.sin (3*Real.pi/10))^2 := by
    nlinarith [sq_nonneg ((37/46 : ℝ)*‖p‖ - ρ)]
  have hxp := angle_lt_of_close_sine x p ρ (3*Real.pi/10)
    s.radius_nonneg hpr hx (by positivity) (by linarith [Real.pi_pos]) hmargin
  have hyp := angle_lt_of_close_sine y p ρ (3*Real.pi/10)
    s.radius_nonneg hpr hy (by positivity) (by linarith [Real.pi_pos]) hmargin
  have htri := angle_le_angle_add_angle y p x
  have hang : angle y x < 3*Real.pi/5 := by
    rw [angle_comm p x] at htri
    linarith
  rw [Complex.angle_eq_abs_arg (pointComplex_ne_zero hw0) (pointComplex_ne_zero hv0)] at hang
  exact hang

end
end DiskCovering.N16.Lower.Classification

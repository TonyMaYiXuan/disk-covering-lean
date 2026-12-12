module

public import DiskCovering.N16.Lower.Classification.SmallCycle

@[expose] public section

/-! The common-boundary-anchor angular detour for adjacent supports. -/

set_option maxHeartbeats 0

namespace DiskCovering.N16.Lower.Classification
open Root (exactRoot)
open Geometry.Basic (length length_vsub_swap vsub)

open DiskCovering.N16.Root

open DiskCovering
open DiskCovering.N16.Lower.Classification.Model
open InnerProductGeometry

noncomputable section

private theorem commonAnchor_sine_bound :
    (37/40 : ℝ) < Real.sin (2*Real.pi/5) := by
  have hangle : 2*Real.pi/5 = Real.pi/2 - Real.pi/10 := by ring
  rw [hangle, Real.sin_pi_div_two_sub]
  have hcos : 1 - (Real.pi/10)^2/2 ≤ Real.cos (Real.pi/10) :=
    Real.one_sub_sq_div_two_le_cos
  have hpi := Real.pi_lt_d20
  have hp := Real.pi_pos
  nlinarith

/-- A point within three rods of a unit anchor lies in one open angular
    window; no orientation or convexity assumption is used. -/
theorem commonAnchor_arg (r θ : ℝ) (x : Point)
    (hr0 : 0 ≤ r) (hr : r ≤ 37/120) (hx : x ≠ (0,0))
    (hclose : ‖pointComplex x - pointComplex (circlePoint θ)‖ ≤ 3*r) :
    |Complex.arg (pointComplex x / pointComplex (circlePoint θ))| < 2*Real.pi/5 := by
  let q := pointComplex (circlePoint θ)
  have hq : ‖q‖ = 1 := pointComplex_circle_norm θ
  have hq0 : 0 < ‖q‖ := by linarith
  have hpr : 3*r < ‖q‖ := by linarith
  have hsin := commonAnchor_sine_bound
  have hsin0 : 0 ≤ Real.sin (2*Real.pi/5) := by linarith
  have hsq : (37/40 : ℝ)^2 < (Real.sin (2*Real.pi/5))^2 := by nlinarith
  have hmargin : (3*r)^2 < ‖q‖^2 * (Real.sin (2*Real.pi/5))^2 := by
    rw [hq]
    nlinarith
  have hang := angle_lt_of_close_sine (pointComplex x) q (3*r) (2*Real.pi/5)
    (by linarith) hpr hclose (by positivity) (by linarith [Real.pi_pos]) hmargin
  have hxn : pointComplex x ≠ 0 := pointComplex_ne_zero hx
  have hqn : q ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hq0)
  rw [Complex.angle_eq_abs_arg hxn hqn] at hang
  exact hang

/-- The two actual signed increments telescope inside a common unit-anchor
    window, giving the net angular detour used for adjacent supports. -/
theorem commonAnchor_net (r θ : ℝ) (x y z : Point)
    (hr0 : 0 ≤ r) (hr : r ≤ 37/120)
    (hx : x ≠ (0,0)) (hy : y ≠ (0,0)) (hz : z ≠ (0,0))
    (hqx : ‖pointComplex x - pointComplex (circlePoint θ)‖ ≤ 3*r)
    (hqy : ‖pointComplex y - pointComplex (circlePoint θ)‖ ≤ 3*r)
    (hqz : ‖pointComplex z - pointComplex (circlePoint θ)‖ ≤ 3*r) :
    |signedIncrement x y + signedIncrement y z| < 4*Real.pi/5 := by
  let q := pointComplex (circlePoint θ)
  have hq0 : 0 < ‖q‖ := by rw [pointComplex_circle_norm]; norm_num
  have hq : q ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hq0)
  have hxw := commonAnchor_arg r θ x hr0 hr hx hqx
  have hyw := commonAnchor_arg r θ y hr0 hr hy hqy
  have hzw := commonAnchor_arg r θ z hr0 hr hz hqz
  have hxy := signedIncrement_eq_arg_sub (pointComplex_ne_zero hx)
    (pointComplex_ne_zero hy) hq hxw hyw
  have hyz := signedIncrement_eq_arg_sub (pointComplex_ne_zero hy)
    (pointComplex_ne_zero hz) hq hyw hzw
  change |Complex.arg (pointComplex y / pointComplex x) +
    Complex.arg (pointComplex z / pointComplex y)| < 4*Real.pi/5
  rw [hxy, hyz]
  have habs := abs_sub (Complex.arg (pointComplex z/q)) (Complex.arg (pointComplex x/q))
  have heq : Complex.arg (pointComplex y/q) - Complex.arg (pointComplex x/q) +
      (Complex.arg (pointComplex z/q) - Complex.arg (pointComplex y/q)) =
        Complex.arg (pointComplex z/q) - Complex.arg (pointComplex x/q) := by ring
  rw [heq]
  linarith

/-- Three actual rods imply the anchor-to-inner distance bound. -/
theorem anchor_three_rods (r : ℝ) (q b w x : Point)
    (hqb : length (vsub q b) ≤ r) (hwb : length (vsub w b) ≤ r)
    (hwx : length (vsub w x) ≤ r) :
    ‖pointComplex x - pointComplex q‖ ≤ 3*r := by
  let x' := pointComplex x
  let q' := pointComplex q
  let b' := pointComplex b
  let w' := pointComplex w
  have hxw : ‖x'-w'‖ ≤ r := by
    dsimp [x', w']
    rw [pointComplex_sub, pointComplex_norm, length_vsub_swap]
    exact hwx
  have hwb' : ‖w'-b'‖ ≤ r := by
    dsimp [w', b']
    rw [pointComplex_sub, pointComplex_norm]
    exact hwb
  have hbq : ‖b'-q'‖ ≤ r := by
    dsimp [b', q']
    rw [pointComplex_sub, pointComplex_norm, length_vsub_swap]
    exact hqb
  have ht := norm_add_le (x'-w') (w'-b')
  have hu := norm_add_le ((x'-w')+(w'-b')) (b'-q')
  have he : (x'-w')+(w'-b')+(b'-q') = x'-q' := by ring
  rw [he] at hu
  change ‖x'-q'‖ ≤ 3*r
  linarith

/-- Actual `TwoCoreInput` face and anchor rods supply the three-rod bound. -/
theorem twoCore_left_anchor_near (ρ : ℝ) (s : TwoCoreInput ρ)
    (i : Fin s.B) (v : Fin 16) (h : Fin s.faces.length)
    (hi : i.val ∈ faceVertices (s.faces.get h))
    (hv : v.val ∈ faceVertices (s.faces.get h)) :
    ‖pointComplex (s.centers v) -
      pointComplex (circlePoint (s.boundary.angle ⟨i.val, by omega⟩))‖ ≤ 3*ρ := by
  let owner : Fin 16 := ⟨i.val, lt_of_lt_of_le i.isLt s.boundary_le⟩
  exact anchor_three_rods ρ _ _ _ _ (s.boundary.left_rod i)
    (s.witness_rods h owner hi) (s.witness_rods h v hv)

theorem twoCore_right_anchor_near (ρ : ℝ) (s : TwoCoreInput ρ)
    (i : Fin s.B) (v : Fin 16) (h : Fin s.faces.length)
    (hi : i.val ∈ faceVertices (s.faces.get h))
    (hv : v.val ∈ faceVertices (s.faces.get h)) :
    ‖pointComplex (s.centers v) -
      pointComplex (circlePoint (s.boundary.angle ⟨i.val+1, by omega⟩))‖ ≤ 3*ρ := by
  let owner : Fin 16 := ⟨i.val, lt_of_lt_of_le i.isLt s.boundary_le⟩
  exact anchor_three_rods ρ _ _ _ _ (s.boundary.right_rod i)
    (s.witness_rods h owner hi) (s.witness_rods h v hv)

theorem twoCore_radius_le_sharp (ρ : ℝ) (s : TwoCoreInput ρ) : ρ ≤ 37/120 := by
  have hf := Root.exactRoot.radius_lt_force_upper
  have hn : (30821980189863 : ℝ)/10^14 < 37/120 := by norm_num
  exact le_of_lt (s.radius_lt.trans (hf.trans hn))

/-- An actual inner site in a common face has the certified anchor window. -/
theorem twoCore_left_anchor_arg (ρ : ℝ) (s : TwoCoreInput ρ)
    (i : Fin s.B) (v : Fin 16) (h : Fin s.faces.length)
    (hi : i.val ∈ faceVertices (s.faces.get h))
    (hv : v.val ∈ faceVertices (s.faces.get h)) (hv0 : s.centers v ≠ (0,0)) :
    |Complex.arg (pointComplex (s.centers v) /
      pointComplex (circlePoint (s.boundary.angle ⟨i.val, by omega⟩)))| < 2*Real.pi/5 := by
  exact commonAnchor_arg ρ _ _ s.radius_nonneg (twoCore_radius_le_sharp ρ s) hv0
    (twoCore_left_anchor_near ρ s i v h hi hv)

theorem twoCore_right_anchor_arg (ρ : ℝ) (s : TwoCoreInput ρ)
    (i : Fin s.B) (v : Fin 16) (h : Fin s.faces.length)
    (hi : i.val ∈ faceVertices (s.faces.get h))
    (hv : v.val ∈ faceVertices (s.faces.get h)) (hv0 : s.centers v ≠ (0,0)) :
    |Complex.arg (pointComplex (s.centers v) /
      pointComplex (circlePoint (s.boundary.angle ⟨i.val+1, by omega⟩)))| < 2*Real.pi/5 := by
  exact commonAnchor_arg ρ _ _ s.radius_nonneg (twoCore_radius_le_sharp ρ s) hv0
    (twoCore_right_anchor_near ρ s i v h hi hv)

end
end DiskCovering.N16.Lower.Classification

module

public import DiskCovering.N16.Lower.Classification.TwoCoreEdge
public import DiskCovering.N16.Lower.Classification.TwoCoreArc
public import DiskCovering.Geometry.Basic.AngleIncrement

@[expose] public section

/-! Actual adjacent-fan endpoints consume one 0.7-turn angular budget. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open DiskCovering
open DiskCovering.N16.Lower.Classification.Model
open scoped RealInnerProductSpace
open InnerProductGeometry

noncomputable section

/-- Once the three local real increments have been lifted consistently,
three actual supported faces give the shared 0.7-turn bound used by the
nine-owner obstruction. -/
theorem twoCore_adjacent_fan_span (ρ : ℝ) (s : TwoCoreInput ρ)
    (il im ir : Fin s.B) (u v : Fin 16) (hl hm hr : Fin s.faces.length)
    (hlo : il.val ∈ faceVertices (s.faces.get hl))
    (hlu : u.val ∈ faceVertices (s.faces.get hl))
    (hmo : im.val ∈ faceVertices (s.faces.get hm))
    (hmu : u.val ∈ faceVertices (s.faces.get hm))
    (hmv : v.val ∈ faceVertices (s.faces.get hm))
    (hro : ir.val ∈ faceVertices (s.faces.get hr))
    (hrv : v.val ∈ faceVertices (s.faces.get hr))
    (left x y right : ℝ)
    (hleft : 2*Real.pi*(x-left) = Complex.arg (pointComplex (s.centers u) /
      pointComplex (circlePoint (s.boundary.angle ⟨il.val, by omega⟩))))
    (hmid : 2*Real.pi*(y-x) = signedIncrement (s.centers u) (s.centers v))
    (hright : 2*Real.pi*(right-y) = Complex.arg
      (pointComplex (circlePoint (s.boundary.angle ⟨ir.val+1, by omega⟩)) /
        pointComplex (s.centers v))) :
    right-left < 7/10 := by
  have hu0 := twoCore_face_site_nonzero ρ s il u hl hlo hlu
  have hv0 := twoCore_face_site_nonzero ρ s ir v hr hro hrv
  have hL := twoCore_left_anchor_arg ρ s il u hl hlo hlu hu0
  have hM := twoCore_face_edge_sharp_actual ρ s im u v hm hmo hmu hmv
  have hR := twoCore_right_anchor_arg ρ s ir v hr hro hrv hv0
  let q := pointComplex (circlePoint (s.boundary.angle ⟨ir.val+1, by omega⟩))
  let p := pointComplex (s.centers v)
  have hq : q ≠ 0 := norm_ne_zero_iff.mp (by rw [pointComplex_circle_norm]; norm_num)
  have hp : p ≠ 0 := pointComplex_ne_zero hv0
  change |Complex.arg (p/q)| < 2*Real.pi/5 at hR
  have hreverse : |Complex.arg (q/p)| < 2*Real.pi/5 := by
    rw [← Complex.angle_eq_abs_arg hq hp, angle_comm,
      Complex.angle_eq_abs_arg hp hq]
    exact hR
  have hL' := (abs_lt.mp hL).2
  have hM' := (abs_lt.mp hM).2
  have hR' := (abs_lt.mp hreverse).2
  rw [← hleft] at hL'
  rw [← hmid] at hM'
  change 2*Real.pi*(right-y) = Complex.arg (q/p) at hright
  rw [← hright] at hR'
  have htotal : 2*Real.pi*(right-left) < 7*Real.pi/5 := by nlinarith
  nlinarith [Real.pi_pos]

private theorem circle_arg_mod_period (t : ℝ) :
    (Complex.arg (pointComplex (circlePoint t)) : Real.Angle) = (t : Real.Angle) := by
  have h : pointComplex (circlePoint t) = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
    apply Complex.ext <;>
      simp [pointComplex, circlePoint, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  rw [h]
  simpa using Complex.arg_cos_add_sin_mul_I_coe_angle (t : Real.Angle)

private theorem circle_complex_nonzero (t : ℝ) : pointComplex (circlePoint t) ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [pointComplex_circle_norm]
  norm_num

/-- Two short anchor windows on the same center agree on an ordered lift
when the anchors are separated by less than three fifths of a turn. -/
theorem shared_anchor_lift (p : ℂ) (hp : p ≠ 0) (a b : ℝ)
    (hab : 0 ≤ b - a) (hspan : b - a < 6 * Real.pi / 5)
    (ha : |Complex.arg (p / pointComplex (circlePoint a))| < 2 * Real.pi / 5)
    (hb : |Complex.arg (p / pointComplex (circlePoint b))| < 2 * Real.pi / 5) :
    b - a = Complex.arg (p / pointComplex (circlePoint a)) -
      Complex.arg (p / pointComplex (circlePoint b)) := by
  let x := Complex.arg (p / pointComplex (circlePoint a))
  let y := Complex.arg (p / pointComplex (circlePoint b))
  have hmod : ((b - a - (x - y) : ℝ) : Real.Angle) = 0 := by
    simp only [x, y, Real.Angle.coe_sub,
      Complex.arg_div_coe_angle hp (circle_complex_nonzero a),
      Complex.arg_div_coe_angle hp (circle_complex_nonzero b), circle_arg_mod_period]
    abel
  have hshort : |b - a - (x - y)| < 2 * Real.pi := by
    rw [abs_lt]
    have hx := abs_lt.mp ha
    have hy := abs_lt.mp hb
    change - (2 * Real.pi / 5) < x ∧ x < 2 * Real.pi / 5 at hx
    change - (2 * Real.pi / 5) < y ∧ y < 2 * Real.pi / 5 at hy
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, Real.pi_pos]
  exact sub_eq_zero.mp (Geometry.Basic.AngleIncrement.angle_zero_of_abs_lt_two_pi hmod hshort)

/-- Four adjacent fans use one real lift for all the supported edges. The
last anchor is the first anchor one turn later, and the fifth point repeats
the first point. Left and right windows use the actual common support. -/
theorem four_fan_lift (p : Fin 5 → ℂ) (a : Fin 5 → ℝ)
    (hp : ∀ j, p j ≠ 0) (hp_period : p 4 = p 0)
    (ha_period : a 4 = a 0 + 2 * Real.pi)
    (hwidth : ∀ j : Fin 4, 0 ≤ a j.succ - a j.castSucc ∧
      a j.succ - a j.castSucc < 6 * Real.pi / 5)
    (hleft : ∀ j, |Complex.arg (p j / pointComplex (circlePoint (a j)))| <
      2 * Real.pi / 5)
    (hright : ∀ j : Fin 4,
      |Complex.arg (p j.castSucc / pointComplex (circlePoint (a j.succ)))| <
        2 * Real.pi / 5) :
    ∃ x : Fin 5 → ℝ, x 4 = x 0 + 2 * Real.pi ∧
      (∀ j, x j = a j + Complex.arg (p j / pointComplex (circlePoint (a j)))) ∧
      (∀ j : Fin 4, x j.succ - x j.castSucc =
        Complex.arg (p j.succ / p j.castSucc)) := by
  let x (j : Fin 5) := a j + Complex.arg (p j / pointComplex (circlePoint (a j)))
  refine ⟨x, ?_, fun _ => rfl, ?_⟩
  · dsimp [x]
    rw [hp_period, ha_period]
    simp only [circlePoint, Real.cos_add_two_pi, Real.sin_add_two_pi]
    ring
  · intro j
    have h := shared_anchor_lift (p j.castSucc) (hp _) _ _ (hwidth j).1 (hwidth j).2
      (hleft j.castSucc) (hright j)
    have hinc := signedIncrement_eq_arg_sub (hp j.castSucc) (hp j.succ)
      (circle_complex_nonzero (a j.succ)) (hright j) (hleft j.succ)
    dsimp [x]
    linarith

/-- Exact shared-anchor lift, including a cut across the original boundary
seam. The angles are an ordered lift of the actual left and right anchors
and the left anchor of the common support. Each fan has width under 3/5 turn. -/
theorem twoCore_adjacent_fan_shared_anchor (ρ : ℝ) (s : TwoCoreInput ρ)
    (il im ir : Fin s.B) (u v : Fin 16) (hl hm hr : Fin s.faces.length)
    (hlo : il.val ∈ faceVertices (s.faces.get hl))
    (hlu : u.val ∈ faceVertices (s.faces.get hl))
    (hmo : im.val ∈ faceVertices (s.faces.get hm))
    (hmu : u.val ∈ faceVertices (s.faces.get hm))
    (hmv : v.val ∈ faceVertices (s.faces.get hm))
    (hro : ir.val ∈ faceVertices (s.faces.get hr))
    (hrv : v.val ∈ faceVertices (s.faces.get hr))
    (left mid right : ℝ)
    (hleft : circlePoint left = circlePoint (s.boundary.angle ⟨il.val, by omega⟩))
    (hmid : circlePoint mid = circlePoint (s.boundary.angle ⟨im.val, by omega⟩))
    (hright : circlePoint right = circlePoint (s.boundary.angle ⟨ir.val+1, by omega⟩))
    (hlmid : 0 ≤ mid - left) (hmidr : 0 ≤ right - mid)
    (hfanL : mid - left < 6 * Real.pi / 5) (hfanR : right - mid < 6 * Real.pi / 5) :
    right - left < 7 * Real.pi / 5 := by
  have hu0 := twoCore_face_site_nonzero ρ s il u hl hlo hlu
  have hv0 := twoCore_face_site_nonzero ρ s ir v hr hro hrv
  have ha := twoCore_left_anchor_arg ρ s il u hl hlo hlu hu0
  have hb := twoCore_left_anchor_arg ρ s im u hm hmo hmu hu0
  have hc := twoCore_left_anchor_arg ρ s im v hm hmo hmv hv0
  have hd := twoCore_right_anchor_arg ρ s ir v hr hro hrv hv0
  rw [← hleft] at ha
  rw [← hmid] at hb hc
  rw [← hright] at hd
  have h₁ := shared_anchor_lift _ (pointComplex_ne_zero hu0) _ _ hlmid hfanL ha hb
  have h₂ := shared_anchor_lift _ (pointComplex_ne_zero hv0) _ _ hmidr hfanR hc hd
  have h₃ := signedIncrement_eq_arg_sub (pointComplex_ne_zero hu0) (pointComplex_ne_zero hv0)
    (circle_complex_nonzero mid) hb hc
  have he := twoCore_face_edge_sharp_actual ρ s im u v hm hmo hmu hmv
  unfold signedIncrement at he
  linarith [(abs_lt.mp ha).2, (abs_lt.mp hd).1, (abs_lt.mp he).2]

/-- The same ordered lift cannot include nine actual B12 owner arcs. -/
theorem twoCore_nine_owner_shared_anchor_false (ρ : ℝ) (s : TwoCoreInput ρ)
    (hB : s.B = 12) (selected : Finset (Fin s.B)) (hcard : selected.card = 9)
    (span : ℝ) (hspan : span < 7 * Real.pi / 5)
    (hcontains : 2 * Real.pi * (∑ j ∈ selected, twoCoreArc ρ s j) ≤ span) : False := by
  have h := twoCore_nine_arc_budget ρ s hB selected hcard
  nlinarith [mul_lt_mul_of_pos_left h (show 0 < 2 * Real.pi by positivity)]

end
end DiskCovering.N16.Lower.Classification

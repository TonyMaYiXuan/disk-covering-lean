module

public import DiskCovering.N16.Lower.Classification.Model
public import Mathlib.Analysis.Complex.Angle
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

@[expose] public section

/-! Local angular bounds for the actual small-cycle input. -/

set_option maxHeartbeats 0

namespace DiskCovering.N16.Lower.Classification
open Root (exactRoot)
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap sqNorm vsub)

open DiskCovering.N16.Root

open scoped BigOperators RealInnerProductSpace
open DiskCovering
open DiskCovering.N16.Lower.Classification.Model
open InnerProductGeometry

noncomputable section

/-- A point in a sufficiently small ball around a nonzero vector lies in a
    cone of aperture strictly smaller than π/3 about that vector. -/
theorem angle_lt_pi_div_three_of_close
    (x p : ℂ) (r : ℝ) (hr : 0 ≤ r) (hrmax : r ≤ 5/16)
    (hp : 1 - 2*r ≤ ‖p‖) (hx : ‖x-p‖ ≤ r) :
    angle x p < Real.pi / 3 := by
  have hp0 : 0 < ‖p‖ := by nlinarith
  have hnorm : ‖p‖ ≤ ‖x‖ + ‖x-p‖ := by
    have h := norm_add_le x (p-x)
    have heq : x + (p-x) = p := by ring
    rw [heq, norm_sub_rev] at h
    exact h
  have hx0 : 0 < ‖x‖ := by
    have hn := norm_nonneg x
    nlinarith
  have hsq : ‖x-p‖^2 ≤ r^2 := by
    nlinarith [norm_nonneg (x-p)]
  have hmargin : 4*r^2 < 3*‖p‖^2 := by
    nlinarith [sq_nonneg (‖p‖ - (1-2*r)),
      sq_nonneg (r - 5/16)]
  have hcosId : Real.cos (angle x p) * (‖x‖ * ‖p‖) = ⟪x, p⟫ :=
    cos_angle_mul_norm_mul_norm x p
  have hnormsq := norm_sub_sq_real x p
  have hdotpos : 0 < ⟪x, p⟫ := by
    nlinarith [sq_nonneg (‖x‖ - ‖p‖)]
  have hcospos : 0 < Real.cos (angle x p) := by
    have hp := mul_pos hx0 hp0
    nlinarith
  have hbound : ‖p‖^2 * (1 - (Real.cos (angle x p))^2) ≤ r^2 := by
    nlinarith [sq_nonneg (‖x‖ - Real.cos (angle x p) * ‖p‖)]
  have hcos : (1/2 : ℝ) < Real.cos (angle x p) := by
    by_contra hn
    have hc : Real.cos (angle x p) ≤ 1/2 := le_of_not_gt hn
    have hc2 : (3/4 : ℝ) ≤ 1 - (Real.cos (angle x p))^2 := by
      nlinarith
    have hm := mul_le_mul_of_nonneg_left hc2 (sq_nonneg ‖p‖)
    nlinarith
  by_contra hn
  have hge : Real.pi / 3 ≤ angle x p := le_of_not_gt hn
  have hle := Real.strictAntiOn_cos.antitoneOn
    (show Real.pi / 3 ∈ Set.Icc 0 Real.pi by
      constructor <;> linarith [Real.pi_pos])
    (show angle x p ∈ Set.Icc 0 Real.pi from
      ⟨angle_nonneg x p, angle_le_pi x p⟩) hge
  rw [Real.cos_pi_div_three] at hle
  linarith

/-- General cone estimate; the squared sine comparison is the exact
    certificate needed for a chosen angular threshold. -/
theorem angle_lt_of_close_sine
    (x p : ℂ) (r a : ℝ) (hr : 0 ≤ r) (hp : r < ‖p‖)
    (hx : ‖x-p‖ ≤ r) (ha : 0 ≤ a) (ha2 : a ≤ Real.pi/2)
    (hmargin : r^2 < ‖p‖^2 * (Real.sin a)^2) :
    angle x p < a := by
  have hp0 : 0 < ‖p‖ := lt_of_le_of_lt hr hp
  have hnorm : ‖p‖ ≤ ‖x‖ + ‖x-p‖ := by
    have h := norm_add_le x (p-x)
    have heq : x + (p-x) = p := by ring
    rw [heq, norm_sub_rev] at h
    exact h
  have hx0 : 0 < ‖x‖ := by
    have hn := norm_nonneg x
    linarith
  have hsq : ‖x-p‖^2 ≤ r^2 := by
    nlinarith [norm_nonneg (x-p)]
  have hcosId : Real.cos (angle x p) * (‖x‖ * ‖p‖) = ⟪x, p⟫ :=
    cos_angle_mul_norm_mul_norm x p
  have hnormsq := norm_sub_sq_real x p
  have hdotpos : 0 < ⟪x, p⟫ := by
    nlinarith [sq_nonneg (‖x‖ - ‖p‖)]
  have hcospos : 0 < Real.cos (angle x p) := by
    have hp' := mul_pos hx0 hp0
    nlinarith
  have hbound : ‖p‖^2 * (1 - (Real.cos (angle x p))^2) ≤ r^2 := by
    nlinarith [sq_nonneg (‖x‖ - Real.cos (angle x p) * ‖p‖)]
  have hcos : Real.cos a < Real.cos (angle x p) := by
    by_contra hn
    have hc : Real.cos (angle x p) ≤ Real.cos a := le_of_not_gt hn
    have ha_cos : 0 ≤ Real.cos a := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos], ha2⟩
    have hc2 : (Real.cos (angle x p))^2 ≤ (Real.cos a)^2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hc2 (sq_nonneg ‖p‖)
    have htrig := Real.sin_sq_add_cos_sq a
    nlinarith
  by_contra hn
  have hge : a ≤ angle x p := le_of_not_gt hn
  have hle := Real.strictAntiOn_cos.antitoneOn
    (show a ∈ Set.Icc 0 Real.pi by
      constructor
      · exact ha
      · linarith [Real.pi_pos])
    (show angle x p ∈ Set.Icc 0 Real.pi from
      ⟨angle_nonneg x p, angle_le_pi x p⟩) hge
  linarith

theorem pointComplex_sub (p q : Point) :
    pointComplex p - pointComplex q = pointComplex (vsub p q) := by
  apply Complex.ext <;> rfl

theorem pointComplex_norm (p : Point) : ‖pointComplex p‖ = length p := by
  apply (sq_eq_sq₀ (norm_nonneg _) (length_nonneg _)).mp
  rw [← Complex.normSq_eq_norm_sq, length_sq]
  simp [Complex.normSq_apply, pointComplex, sqNorm, pow_two]

theorem pointComplex_circle_norm (θ : ℝ) : ‖pointComplex (circlePoint θ)‖ = 1 := by
  rw [pointComplex_norm]
  unfold length sqNorm circlePoint
  simp [Real.cos_sq_add_sin_sq]

theorem pointComplex_ne_zero {p : Point} (hp : p ≠ (0, 0)) : pointComplex p ≠ 0 := by
  intro h
  apply hp
  apply Prod.ext
  · simpa [pointComplex] using congrArg Complex.re h
  · simpa [pointComplex] using congrArg Complex.im h

theorem smallCycle_radius_le (k : ℕ) (s : SmallCycleInput k) : s.ρ ≤ 5/16 := by
  have h := Root.exactRoot.radius_lt_force_upper
  have hf : (30821980189863 : ℝ)/10^14 < 5/16 := by norm_num
  exact le_of_lt (s.radius_lt.trans (h.trans hf))

theorem smallCycle_radius_le_sharp (k : ℕ) (s : SmallCycleInput k) :
    s.ρ ≤ 37/120 := by
  have h := Root.exactRoot.radius_lt_force_upper
  have hf : (30821980189863 : ℝ)/10^14 < 37/120 := by norm_num
  exact le_of_lt (s.radius_lt.trans (h.trans hf))

private theorem sin_three_pi_tenths_lower :
    (37/46 : ℝ) < Real.sin (3*Real.pi/10) := by
  have hangle : 3*Real.pi/10 = Real.pi/2 - Real.pi/5 := by ring
  rw [hangle, Real.sin_pi_div_two_sub, Real.cos_pi_div_five]
  have hsqrt : (51/23 : ℝ) < Real.sqrt 5 := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    have hp := Real.sqrt_nonneg 5
    nlinarith
  nlinarith

private theorem sin_two_pi_fifths_lower :
    (74/83 : ℝ) < Real.sin (2*Real.pi/5) := by
  have hangle : 2*Real.pi/5 = Real.pi/2 - Real.pi/10 := by ring
  rw [hangle, Real.sin_pi_div_two_sub]
  have hcos : 1 - (Real.pi/10)^2 / 2 ≤ Real.cos (Real.pi/10) :=
    Real.one_sub_sq_div_two_le_cos
  have hpi := Real.pi_lt_d20
  have hpi0 := Real.pi_pos
  nlinarith

/-- The actual common witness for every supported edge stays at least
    `1-2ρ` from the origin. -/
theorem smallCycle_witness_norm (k : ℕ) (s : SmallCycleInput k) (i : Fin k) :
    1 - 2*s.ρ ≤ ‖pointComplex (s.witness i)‖ := by
  let j := s.support i
  let q := circlePoint (s.boundary.angle ⟨j.val, by omega⟩)
  let b := s.owner j
  let w := s.witness i
  have hqb : ‖pointComplex q - pointComplex b‖ ≤ s.ρ := by
    rw [pointComplex_sub, pointComplex_norm]
    exact s.boundary.left_rod j
  have hbw : ‖pointComplex b - pointComplex w‖ ≤ s.ρ := by
    rw [pointComplex_sub, pointComplex_norm, length_vsub_swap]
    exact s.witness_owner_rod i
  have hq : ‖pointComplex q‖ = 1 := pointComplex_circle_norm _
  have hab : ‖pointComplex q‖ ≤
      ‖pointComplex q - pointComplex b‖ + ‖pointComplex b‖ := by
    have h := norm_add_le (pointComplex q - pointComplex b) (pointComplex b)
    simpa using h
  have hbw' : ‖pointComplex b‖ ≤
      ‖pointComplex b - pointComplex w‖ + ‖pointComplex w‖ := by
    have h := norm_add_le (pointComplex b - pointComplex w) (pointComplex w)
    simpa using h
  linarith

theorem smallCycle_owner_norm (k : ℕ) (s : SmallCycleInput k) (j : Fin s.B) :
    1 - s.ρ ≤ ‖pointComplex (s.owner j)‖ := by
  let q := circlePoint (s.boundary.angle ⟨j.val, by omega⟩)
  have hqb : ‖pointComplex q - pointComplex (s.owner j)‖ ≤ s.ρ := by
    rw [pointComplex_sub, pointComplex_norm]
    exact s.boundary.left_rod j
  have hq : ‖pointComplex q‖ = 1 := pointComplex_circle_norm _
  have h := norm_add_le (pointComplex q - pointComplex (s.owner j))
    (pointComplex (s.owner j))
  simp only [sub_add_cancel] at h
  linarith

theorem smallCycle_edge_owner_dist (k : ℕ) (s : SmallCycleInput k) (i : Fin k) :
    ‖pointComplex (s.point i) - pointComplex (s.owner (s.support i))‖ ≤ 2*s.ρ ∧
    ‖pointComplex (s.point (next i)) - pointComplex (s.owner (s.support i))‖ ≤ 2*s.ρ := by
  have howner :
      ‖pointComplex (s.witness i) - pointComplex (s.owner (s.support i))‖ ≤ s.ρ := by
    rw [pointComplex_sub, pointComplex_norm]
    exact s.witness_owner_rod i
  have hfirst : ‖pointComplex (s.point i) - pointComplex (s.witness i)‖ ≤ s.ρ := by
    rw [pointComplex_sub, pointComplex_norm, length_vsub_swap]
    exact s.witness_first_rod i
  have hsecond : ‖pointComplex (s.point (next i)) - pointComplex (s.witness i)‖ ≤ s.ρ := by
    rw [pointComplex_sub, pointComplex_norm, length_vsub_swap]
    exact s.witness_second_rod i
  have ht1 := norm_add_le
    (pointComplex (s.point i) - pointComplex (s.witness i))
    (pointComplex (s.witness i) - pointComplex (s.owner (s.support i)))
  have ht2 := norm_add_le
    (pointComplex (s.point (next i)) - pointComplex (s.witness i))
    (pointComplex (s.witness i) - pointComplex (s.owner (s.support i)))
  have hid1 : pointComplex (s.point i) - pointComplex (s.witness i) +
      (pointComplex (s.witness i) - pointComplex (s.owner (s.support i))) =
        pointComplex (s.point i) - pointComplex (s.owner (s.support i)) := by ring
  have hid2 : pointComplex (s.point (next i)) - pointComplex (s.witness i) +
      (pointComplex (s.witness i) - pointComplex (s.owner (s.support i))) =
        pointComplex (s.point (next i)) - pointComplex (s.owner (s.support i)) := by ring
  rw [hid1] at ht1
  rw [hid2] at ht2
  constructor <;> linarith

/-- Directions of points in a support owner's `2ρ` ball share an open
    angular window of radius `2π/5`. -/
theorem smallCycle_owner_arg (k : ℕ) (s : SmallCycleInput k)
    (j : Fin s.B) (x : Point) (hx : x ≠ (0, 0))
    (hclose : ‖pointComplex x - pointComplex (s.owner j)‖ ≤ 2*s.ρ) :
    |Complex.arg (pointComplex x / pointComplex (s.owner j))| < 2*Real.pi/5 := by
  let p := pointComplex (s.owner j)
  have hp := smallCycle_owner_norm k s j
  change 1 - s.ρ ≤ ‖p‖ at hp
  have hr := smallCycle_radius_le_sharp k s
  have hr0 := s.radius_nonneg
  have hp0 : 0 < ‖p‖ := by nlinarith
  have hpr : 2*s.ρ < ‖p‖ := by nlinarith
  have hratio : 2*s.ρ ≤ (74/83 : ℝ)*‖p‖ := by nlinarith
  have hsin := sin_two_pi_fifths_lower
  have hsin0 : 0 ≤ Real.sin (2*Real.pi/5) := by linarith
  have hsq : (74/83 : ℝ)^2 < (Real.sin (2*Real.pi/5))^2 := by nlinarith
  have hprod := mul_lt_mul_of_pos_left hsq (sq_pos_of_pos hp0)
  have hmargin : (2*s.ρ)^2 < ‖p‖^2 * (Real.sin (2*Real.pi/5))^2 := by
    nlinarith [sq_nonneg ((74/83 : ℝ)*‖p‖ - 2*s.ρ)]
  have hang := angle_lt_of_close_sine (pointComplex x) p (2*s.ρ) (2*Real.pi/5)
    (by linarith) hpr hclose (by positivity) (by linarith [Real.pi_pos]) hmargin
  have hxn : pointComplex x ≠ 0 := pointComplex_ne_zero hx
  have hpn : p ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hp0)
  rw [Complex.angle_eq_abs_arg hxn hpn] at hang
  exact hang

/-- Principal increments telescope when both endpoints lie in the same
    open half-plane about the reference direction. -/
theorem signedIncrement_eq_arg_sub {x y b : ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hb : b ≠ 0)
    (hxb : |Complex.arg (x/b)| < 2*Real.pi/5)
    (hyb : |Complex.arg (y/b)| < 2*Real.pi/5) :
    Complex.arg (y/x) = Complex.arg (y/b) - Complex.arg (x/b) := by
  have hbnds : Complex.arg (y/b) - Complex.arg (x/b) ∈ Set.Ioc (-Real.pi) Real.pi := by
    have hx' := abs_lt.mp hxb
    have hy' := abs_lt.mp hyb
    constructor <;> linarith [Real.pi_pos]
  have hc : (Complex.arg (y/x) : Real.Angle) =
      ((Complex.arg (y/b) - Complex.arg (x/b) : ℝ) : Real.Angle) := by
    rw [Complex.arg_div_coe_angle hy hx, Real.Angle.coe_sub,
      Complex.arg_div_coe_angle hy hb, Complex.arg_div_coe_angle hx hb]
    abel
  have he := (Complex.arg_coe_angle_eq_iff_eq_toReal).mp hc
  rw [Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hbnds] at he
  exact he

/-- Consecutive edges with the same support have one common angular window;
    the middle vertex cancels in the signed increment. -/
theorem smallCycle_adjacent_shared (k : ℕ) (s : SmallCycleInput k) (i : Fin k)
    (hs : s.support i = s.support (next i)) :
    |signedIncrement (s.point i) (s.point (next i)) +
      signedIncrement (s.point (next i)) (s.point (next (next i)))| <
        4*Real.pi/5 := by
  let j := s.support i
  let b := pointComplex (s.owner j)
  let x := pointComplex (s.point i)
  let y := pointComplex (s.point (next i))
  let z := pointComplex (s.point (next (next i)))
  have hx : x ≠ 0 := pointComplex_ne_zero (s.point_nonzero i)
  have hy : y ≠ 0 := pointComplex_ne_zero (s.point_nonzero (next i))
  have hz : z ≠ 0 := pointComplex_ne_zero (s.point_nonzero (next (next i)))
  have hb0 : 0 < ‖b‖ := by
    have hp := smallCycle_owner_norm k s j
    have hr := smallCycle_radius_le_sharp k s
    dsimp [b]
    linarith
  have hb : b ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hb0)
  have hfirst := smallCycle_edge_owner_dist k s i
  have hsecond := smallCycle_edge_owner_dist k s (next i)
  have hxw : |Complex.arg (x/b)| < 2*Real.pi/5 :=
    smallCycle_owner_arg k s j (s.point i) (s.point_nonzero i) hfirst.1
  have hyw : |Complex.arg (y/b)| < 2*Real.pi/5 :=
    smallCycle_owner_arg k s j (s.point (next i)) (s.point_nonzero (next i)) hfirst.2
  have hzw : |Complex.arg (z/b)| < 2*Real.pi/5 := by
    apply smallCycle_owner_arg k s j (s.point (next (next i)))
      (s.point_nonzero (next (next i)))
    simpa [j, ← hs] using hsecond.2
  have hxy := signedIncrement_eq_arg_sub hx hy hb hxw hyw
  have hyz := signedIncrement_eq_arg_sub hy hz hb hyw hzw
  change |Complex.arg (y/x) + Complex.arg (z/y)| < 4*Real.pi/5
  rw [hxy, hyz]
  have habs := abs_sub (Complex.arg (z/b)) (Complex.arg (x/b))
  have heq : Complex.arg (y/b) - Complex.arg (x/b) +
      (Complex.arg (z/b) - Complex.arg (y/b)) =
      Complex.arg (z/b) - Complex.arg (x/b) := by ring
  rw [heq]
  linarith

/-- A supported edge is strictly smaller than three tenths of a turn. -/
theorem smallCycle_edge_increment_sharp (k : ℕ)
    (s : SmallCycleInput k) (i : Fin k) :
    |signedIncrement (s.point i) (s.point (next i))| < 3*Real.pi/5 := by
  let x := pointComplex (s.point i)
  let y := pointComplex (s.point (next i))
  let p := pointComplex (s.witness i)
  have hx : ‖x-p‖ ≤ s.ρ := by
    dsimp [x, p]
    rw [pointComplex_sub, pointComplex_norm, length_vsub_swap]
    exact s.witness_first_rod i
  have hy : ‖y-p‖ ≤ s.ρ := by
    dsimp [y, p]
    rw [pointComplex_sub, pointComplex_norm, length_vsub_swap]
    exact s.witness_second_rod i
  have hp : 1-2*s.ρ ≤ ‖p‖ := smallCycle_witness_norm k s i
  have hr := smallCycle_radius_le_sharp k s
  have hp0 : 0 < ‖p‖ := by nlinarith [s.radius_nonneg]
  have hpr : s.ρ < ‖p‖ := by nlinarith [s.radius_nonneg]
  have hratio : s.ρ ≤ (37/46 : ℝ)*‖p‖ := by nlinarith
  have hsin := sin_three_pi_tenths_lower
  have hsin0 : 0 ≤ Real.sin (3*Real.pi/10) := by linarith
  have hsq : (37/46 : ℝ)^2 < (Real.sin (3*Real.pi/10))^2 := by nlinarith
  have hprod := mul_lt_mul_of_pos_left hsq (sq_pos_of_pos hp0)
  have hmargin : s.ρ^2 < ‖p‖^2 * (Real.sin (3*Real.pi/10))^2 := by
    nlinarith [sq_nonneg ((37/46 : ℝ)*‖p‖ - s.ρ)]
  have hxp := angle_lt_of_close_sine x p s.ρ (3*Real.pi/10)
    s.radius_nonneg hpr hx (by positivity) (by linarith [Real.pi_pos]) hmargin
  have hyp := angle_lt_of_close_sine y p s.ρ (3*Real.pi/10)
    s.radius_nonneg hpr hy (by positivity) (by linarith [Real.pi_pos]) hmargin
  have htri := angle_le_angle_add_angle y p x
  have hang : angle y x < 3*Real.pi/5 := by
    rw [angle_comm p x] at htri
    linarith
  have hxn : x ≠ 0 := pointComplex_ne_zero (s.point_nonzero i)
  have hyn : y ≠ 0 := pointComplex_ne_zero (s.point_nonzero (next i))
  rw [Complex.angle_eq_abs_arg hyn hxn] at hang
  exact hang

/-- Four-cycle capacity when two consecutive supports coincide. -/
theorem fourCycle_of_adjacent_shared (s : SmallCycleInput 4) (i : Fin 4)
    (hs : s.support i = s.support (next i)) :
    |∑ j : Fin 4, signedIncrement (s.point j) (s.point (next j))| < 2*Real.pi := by
  let f : Fin 4 → ℝ := fun j => signedIncrement (s.point j) (s.point (next j))
  have hf (j : Fin 4) : |f j| < 3*Real.pi/5 :=
    smallCycle_edge_increment_sharp 4 s j
  have hshared : |f i + f (next i)| < 4*Real.pi/5 :=
    smallCycle_adjacent_shared 4 s i hs
  obtain ⟨hl0, hu0⟩ := abs_lt.mp (hf 0)
  obtain ⟨hl1, hu1⟩ := abs_lt.mp (hf 1)
  obtain ⟨hl2, hu2⟩ := abs_lt.mp (hf 2)
  obtain ⟨hl3, hu3⟩ := abs_lt.mp (hf 3)
  have hsum : (∑ j : Fin 4, f j) = f 0 + f 1 + f 2 + f 3 := by
    simp [Fin.sum_univ_succ]
    ring
  change |∑ j : Fin 4, f j| < 2*Real.pi
  rw [hsum]
  fin_cases i
  · change |f 0 + f 1| < 4*Real.pi/5 at hshared
    obtain ⟨hl, hu⟩ := abs_lt.mp hshared
    apply abs_lt.mpr
    constructor <;> linarith
  · change |f 1 + f 2| < 4*Real.pi/5 at hshared
    obtain ⟨hl, hu⟩ := abs_lt.mp hshared
    apply abs_lt.mpr
    constructor <;> linarith
  · change |f 2 + f 3| < 4*Real.pi/5 at hshared
    obtain ⟨hl, hu⟩ := abs_lt.mp hshared
    apply abs_lt.mpr
    constructor <;> linarith
  · change |f 3 + f 0| < 4*Real.pi/5 at hshared
    obtain ⟨hl, hu⟩ := abs_lt.mp hshared
    apply abs_lt.mpr
    constructor <;> linarith

/-- If all four vertices lie in one supporting owner's ball, their
    principal angular increments telescope to zero. -/
theorem fourCycle_of_common_owner (s : SmallCycleInput 4) (j : Fin s.B)
    (hnear : ∀ i : Fin 4,
      ‖pointComplex (s.point i) - pointComplex (s.owner j)‖ ≤ 2*s.ρ) :
    ∑ i : Fin 4, signedIncrement (s.point i) (s.point (next i)) = 0 := by
  let b := pointComplex (s.owner j)
  have hb0 : 0 < ‖b‖ := by
    have hp := smallCycle_owner_norm 4 s j
    have hr := smallCycle_radius_le_sharp 4 s
    dsimp [b]
    linarith
  have hb : b ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hb0)
  let a : Fin 4 → ℝ := fun i => Complex.arg (pointComplex (s.point i) / b)
  have ha (i : Fin 4) : |a i| < 2*Real.pi/5 :=
    smallCycle_owner_arg 4 s j (s.point i) (s.point_nonzero i) (hnear i)
  have hstep (i : Fin 4) :
      signedIncrement (s.point i) (s.point (next i)) = a (next i) - a i := by
    exact signedIncrement_eq_arg_sub
      (pointComplex_ne_zero (s.point_nonzero i))
      (pointComplex_ne_zero (s.point_nonzero (next i))) hb (ha i) (ha (next i))
  simp_rw [hstep]
  simp [Fin.sum_univ_succ, next]
  ring

theorem fourCycle_of_opposite02 (s : SmallCycleInput 4)
    (hs : s.support 0 = s.support 2) :
    |∑ i : Fin 4, signedIncrement (s.point i) (s.point (next i))| < 2*Real.pi := by
  have h0 := smallCycle_edge_owner_dist 4 s 0
  have h2 := smallCycle_edge_owner_dist 4 s 2
  have hnear : ∀ i : Fin 4,
      ‖pointComplex (s.point i) - pointComplex (s.owner (s.support 0))‖ ≤ 2*s.ρ := by
    intro i
    fin_cases i
    · exact h0.1
    · simpa [next] using h0.2
    · simpa [← hs] using h2.1
    · simpa [next, ← hs] using h2.2
  rw [fourCycle_of_common_owner s (s.support 0) hnear]
  simpa using mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos

theorem fourCycle_of_opposite13 (s : SmallCycleInput 4)
    (hs : s.support 1 = s.support 3) :
    |∑ i : Fin 4, signedIncrement (s.point i) (s.point (next i))| < 2*Real.pi := by
  have h1 := smallCycle_edge_owner_dist 4 s 1
  have h3 := smallCycle_edge_owner_dist 4 s 3
  have hnear : ∀ i : Fin 4,
      ‖pointComplex (s.point i) - pointComplex (s.owner (s.support 1))‖ ≤ 2*s.ρ := by
    intro i
    fin_cases i
    · simpa [next, ← hs] using h3.2
    · exact h1.1
    · simpa [next] using h1.2
    · simpa [← hs] using h3.1
  rw [fourCycle_of_common_owner s (s.support 1) hnear]
  simpa using mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos

/-- Every repeated-support four-cycle is covered, including opposite
    support edges and without an ordering assumption on the supports. -/
theorem fourCycle_of_repeated_support (s : SmallCycleInput 4)
    (hrep : ¬ Function.Injective s.support) :
    |∑ i : Fin 4, signedIncrement (s.point i) (s.point (next i))| < 2*Real.pi := by
  by_cases hadj : ∃ i : Fin 4, s.support i = s.support (next i)
  · obtain ⟨i, hi⟩ := hadj
    exact fourCycle_of_adjacent_shared s i hi
  by_cases h02 : s.support 0 = s.support 2
  · exact fourCycle_of_opposite02 s h02
  by_cases h13 : s.support 1 = s.support 3
  · exact fourCycle_of_opposite13 s h13
  have h01 : s.support 0 ≠ s.support 1 := by
    intro h
    apply hadj
    exact ⟨0, by simpa [next] using h⟩
  have h12 : s.support 1 ≠ s.support 2 := by
    intro h
    apply hadj
    exact ⟨1, by simpa [next] using h⟩
  have h23 : s.support 2 ≠ s.support 3 := by
    intro h
    apply hadj
    exact ⟨2, by simpa [next] using h⟩
  have h30 : s.support 3 ≠ s.support 0 := by
    intro h
    apply hadj
    exact ⟨3, by simpa [next] using h⟩
  apply False.elim
  apply hrep
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Every actual edge has principal angular increment strictly below
    two thirds of π. -/
theorem smallCycle_edge_increment (k : ℕ) (s : SmallCycleInput k) (i : Fin k) :
    |signedIncrement (s.point i) (s.point (next i))| < 2*Real.pi/3 := by
  let x := pointComplex (s.point i)
  let y := pointComplex (s.point (next i))
  let p := pointComplex (s.witness i)
  have hx : ‖x-p‖ ≤ s.ρ := by
    dsimp [x, p]
    rw [pointComplex_sub, pointComplex_norm, length_vsub_swap]
    exact s.witness_first_rod i
  have hy : ‖y-p‖ ≤ s.ρ := by
    dsimp [y, p]
    rw [pointComplex_sub, pointComplex_norm, length_vsub_swap]
    exact s.witness_second_rod i
  have hp : 1-2*s.ρ ≤ ‖p‖ := smallCycle_witness_norm k s i
  have hxp := angle_lt_pi_div_three_of_close x p s.ρ s.radius_nonneg
    (smallCycle_radius_le k s) hp hx
  have hyp := angle_lt_pi_div_three_of_close y p s.ρ s.radius_nonneg
    (smallCycle_radius_le k s) hp hy
  have htri := angle_le_angle_add_angle y p x
  have hang : angle y x < 2*Real.pi/3 := by
    rw [angle_comm p x] at htri
    linarith
  have hxn : x ≠ 0 := pointComplex_ne_zero (s.point_nonzero i)
  have hyn : y ≠ 0 := pointComplex_ne_zero (s.point_nonzero (next i))
  rw [Complex.angle_eq_abs_arg hyn hxn] at hang
  exact hang

/-- The triangular part of the independent local cycle contract. -/
theorem threeCycleGoal (s : SmallCycleInput 3) :
    |∑ i : Fin 3, signedIncrement (s.point i) (s.point (next i))| < 2*Real.pi := by
  have hsum := Finset.sum_lt_sum
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) =>
      le_of_lt (smallCycle_edge_increment 3 s i))
    ⟨0, Finset.mem_univ _, smallCycle_edge_increment 3 s 0⟩
  have hbound :
      (∑ i : Fin 3, |signedIncrement (s.point i) (s.point (next i))|) <
        2*Real.pi := by
    simp only [Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul] at hsum
    linarith
  exact lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) hbound

end
end DiskCovering.N16.Lower.Classification

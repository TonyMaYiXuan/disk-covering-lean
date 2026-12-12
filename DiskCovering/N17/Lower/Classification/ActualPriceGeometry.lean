module

public import DiskCovering.N17.Lower.Classification.ActualPriceInput
public import DiskCovering.N17.Lower.Classification.ArcBounds

@[expose] public section

/-! Geometric meaning of the 56 original collar prices.

Every radius in this file is the norm of the actual boundary owner.  F
uses its two actual responsibility endpoints; Q uses the actual near/far
endpoints of an ear; G uses the full U-footprint of that same owner.
The finite price certificates do not impose symmetry on these points.
-/

namespace DiskCovering.N17.Lower.Classification.ActualPrice

open DiskCovering.N17.Lower.Classification.DirectCertificate DiskCovering.Geometry.Basic.AngleIncrement
open scoped RealInnerProductSpace
open InnerProductGeometry

noncomputable section

theorem cast_U : (U : ℝ) = structuralUpper := by norm_num [U, structuralUpper]

theorem two_anchor_quadratic (q₀ q₁ b : ℂ) (r C : ℝ)
    (hr : 0 ≤ r) (hq₀ : ‖q₀‖ = 1) (hq₁ : ‖q₁‖ = 1)
    (h₀ : ‖q₀ - b‖ ≤ r) (h₁ : ‖q₁ - b‖ ≤ r)
    (hsum : ‖q₀ + q₁‖ ≤ 2 * C) :
    1 + ‖b‖^2 - 2 * C * ‖b‖ ≤ r^2 := by
  have hs₀ : ‖q₀ - b‖^2 ≤ r^2 := by nlinarith [norm_nonneg (q₀ - b)]
  have hs₁ : ‖q₁ - b‖^2 ≤ r^2 := by nlinarith [norm_nonneg (q₁ - b)]
  have he₀ := norm_sub_sq_real q₀ b
  have he₁ := norm_sub_sq_real q₁ b
  rw [hq₀] at he₀
  rw [hq₁] at he₁
  have hi := real_inner_le_norm (q₀ + q₁) b
  rw [inner_add_left] at hi
  have hm := mul_le_mul_of_nonneg_right hsum (norm_nonneg b)
  nlinarith

theorem two_circle_anchor_conditions {θ₀ θ₁ a : ℝ} (b : ℂ)
    (ha : 0 ≤ a ∧ a ≤ 1 / 2) (hgap : θ₁ - θ₀ = 2 * Real.pi * a)
    (h₀ : ‖pointComplex (circlePoint θ₀) - b‖ ≤ (U : ℝ))
    (h₁ : ‖pointComplex (circlePoint θ₁) - b‖ ≤ (U : ℝ)) :
    RadialConditions .f a ‖b‖ := by
  have hgap0 : 0 ≤ θ₁ - θ₀ := by rw [hgap]; exact mul_nonneg (by positivity) ha.1
  have hgapPi : θ₁ - θ₀ ≤ Real.pi := by nlinarith [Real.pi_pos]
  have hs := circle_sum_norm θ₀ θ₁ hgap0 hgapPi
  have he : (θ₁ - θ₀) / 2 = Real.pi * a := by rw [hgap]; ring
  rw [he] at hs
  exact two_anchor_quadratic _ _ b (U : ℝ) (Real.cos (Real.pi * a))
    (by norm_num [U]) (pointComplex_circle_norm _) (pointComplex_circle_norm _)
    h₀ h₁ hs.le

theorem weighted_circle_norm_sq (θ₀ θ₁ w : ℝ) :
    ‖w • pointComplex (circlePoint θ₀) +
      (1 - w) • pointComplex (circlePoint θ₁)‖^2 =
      weightedNormSq w (Real.cos (θ₁ - θ₀)) := by
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, pointComplex, circlePoint]
  simp only [smul_eq_mul, ← pow_two]
  have hp :
      (w * Real.cos θ₀ + (1 - w) * Real.cos θ₁)^2 +
        (w * Real.sin θ₀ + (1 - w) * Real.sin θ₁)^2 =
      w^2 * (Real.cos θ₀^2 + Real.sin θ₀^2) +
        (1 - w)^2 * (Real.cos θ₁^2 + Real.sin θ₁^2) +
        2 * w * (1 - w) *
          (Real.cos θ₁ * Real.cos θ₀ + Real.sin θ₁ * Real.sin θ₀) := by ring
  rw [hp, Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, ← Real.cos_sub]
  simp [weightedNormSq]

theorem ear_anchor_conditions_of_cos {θ₀ θ₁ h : ℝ} (b : ℂ)
    (hgap : Real.cos (θ₁ - θ₀) = Real.cos (2 * Real.pi * h))
    (hnear : ‖pointComplex (circlePoint θ₀) - b‖ ≤ (U : ℝ))
    (hfar : ‖pointComplex (circlePoint θ₁) - b‖ ≤ 3 * (U : ℝ)) :
    RadialConditions .q h ‖b‖ := by
  intro w hw0 hw1
  have he := weighted_circle_norm_sq θ₀ θ₁ w
  rw [hgap] at he
  have hs : ‖w • pointComplex (circlePoint θ₀) +
      (1 - w) • pointComplex (circlePoint θ₁)‖ =
      Real.sqrt (weightedNormSq w (Real.cos (2 * Real.pi * h))) := by
    rw [← he, Real.sqrt_sq (norm_nonneg _)]
  exact weighted_anchor_quadratic _ _ b (U : ℝ) w _ (by norm_num [U])
    hw0 hw1 (pointComplex_circle_norm _) (pointComplex_circle_norm _)
    hnear hfar hs.le

theorem ear_anchor_conditions {θ₀ θ₁ h : ℝ} (b : ℂ)
    (hgap : θ₁ - θ₀ = 2 * Real.pi * h)
    (hnear : ‖pointComplex (circlePoint θ₀) - b‖ ≤ (U : ℝ))
    (hfar : ‖pointComplex (circlePoint θ₁) - b‖ ≤ 3 * (U : ℝ)) :
    RadialConditions .q h ‖b‖ :=
  ear_anchor_conditions_of_cos b (by rw [hgap]) hnear hfar

theorem owner_norm_gt_two_U {q b : ℂ} {ρ : ℝ}
    (hq : ‖q‖ = 1) (hρ : ρ < (U : ℝ)) (hrod : ‖q - b‖ ≤ ρ) :
    2 * (U : ℝ) < ‖b‖ := by
  have ht := norm_add_le (q - b) b
  rw [sub_add_cancel, hq] at ht
  have hU : 3 * (U : ℝ) < 1 := by norm_num [U]
  linarith

/-- A real BII witness controls the signed core increment.  The two
core points need not have positive individual angle increments. -/
theorem witness_increment_abs_price {x y : Point} {w b : ℂ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ < (U : ℝ)) (hb : 2 * (U : ℝ) < ‖b‖)
    (hx : ‖pointComplex x - w‖ ≤ ρ) (hy : ‖pointComplex y - w‖ ≤ ρ)
    (hw : ‖w - b‖ ≤ ρ) :
    |signedIncrement x y| / (2 * Real.pi) ≤ radialValue .f ‖b‖ := by
  let t : ℝ := ‖b‖ - (U : ℝ)
  let s : ℝ := (U : ℝ) / t
  let β : ℝ := Real.arcsin s
  have hU : (0 : ℝ) < (U : ℝ) := by norm_num [U]
  have ht : 0 < t := by dsimp [t]; linarith
  have hs0 : 0 < s := div_pos hU ht
  have hs1 : s < 1 := by
    apply (div_lt_one ht).mpr
    dsimp [t]
    linarith
  have hβ0 : 0 ≤ β := by
    have h := Real.arcsin_le_arcsin hs0.le
    simpa [β] using h
  have hβhalf : β ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsin : Real.sin β = s := Real.sin_arcsin (by linarith) hs1.le
  have hn := norm_add_le w (b - w)
  have hne : w + (b - w) = b := by ring
  rw [hne, norm_sub_rev] at hn
  have hwt : t < ‖w‖ := by dsimp [t]; linarith
  have hwr : ρ < ‖w‖ := by dsimp [t] at hwt; linarith
  have hproduct : ρ < ‖w‖ * Real.sin β := by
    rw [hsin]
    have he : t * s = (U : ℝ) := by dsimp [s]; field_simp [ne_of_gt ht]
    have hm := mul_lt_mul_of_pos_right hwt hs0
    linarith
  have hmargin : ρ^2 < ‖w‖^2 * (Real.sin β)^2 := by
    have hwpos : 0 ≤ ‖w‖ * Real.sin β := by rw [hsin]; positivity
    nlinarith
  have hxa := angle_lt_of_close_sine (pointComplex x) w ρ β hρ0 hwr hx
    hβ0 hβhalf hmargin
  have hya := angle_lt_of_close_sine (pointComplex y) w ρ β hρ0 hwr hy
    hβ0 hβhalf hmargin
  have hxne : pointComplex x ≠ 0 := by
    intro he
    rw [he, zero_sub, norm_neg] at hx
    linarith
  have hyne : pointComplex y ≠ 0 := by
    intro he
    rw [he, zero_sub, norm_neg] at hy
    linarith
  have hang := angle_le_angle_add_angle (pointComplex y) w (pointComplex x)
  rw [angle_comm w (pointComplex x)] at hang
  have hfinal : angle (pointComplex y) (pointComplex x) < 2 * β := by linarith
  rw [Complex.angle_eq_abs_arg hyne hxne] at hfinal
  change |signedIncrement x y| < 2 * β at hfinal
  have hδ : |signedIncrement x y| ≤ 2 * β := hfinal.le
  have hbound : |signedIncrement x y| / (2 * Real.pi) ≤ β / Real.pi := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
    have he : β / Real.pi * (2 * Real.pi) = 2 * β := by
      field_simp [ne_of_gt Real.pi_pos]
    rwa [he]
  exact hbound

theorem witness_increment_price {x y : Point} {w b : ℂ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ < (U : ℝ)) (hb : 2 * (U : ℝ) < ‖b‖)
    (hx : ‖pointComplex x - w‖ ≤ ρ) (hy : ‖pointComplex y - w‖ ≤ ρ)
    (hw : ‖w - b‖ ≤ ρ) :
    signedIncrement x y / (2 * Real.pi) ≤ radialValue .f ‖b‖ := by
  exact (div_le_div_of_nonneg_right (le_abs_self _)
    (by positivity : 0 ≤ 2 * Real.pi)).trans
      (witness_increment_abs_price hρ0 hρ hb hx hy hw)

def footprintAngle (r : ℝ) : ℝ :=
  Real.arccos ((1 + r^2 - (U : ℝ)^2) / (2 * r))

def footprintSpan (r : ℝ) : ℝ := footprintAngle r / Real.pi

def ownerWindow (r : ℝ) : ℝ := footprintSpan r + radialValue .g r

/-- The complete footprint exists for any owner reaching the unit circle.
No replacement of its radius by the smaller quadratic root occurs. -/
theorem footprint_properties {q b : ℂ} (hq : ‖q‖ = 1)
    (hrod : ‖q - b‖ ≤ (U : ℝ)) :
    0 < ‖b‖ ∧ 0 ≤ footprintAngle ‖b‖ ∧ footprintAngle ‖b‖ ≤ Real.pi / 2 ∧
    0 ≤ footprintSpan ‖b‖ ∧ footprintSpan ‖b‖ < (193 / 2000 : ℝ) ∧
    RadialConditions .g (footprintSpan ‖b‖) ‖b‖ := by
  let r := ‖b‖
  let X := (1 + r^2 - (U : ℝ)^2) / (2 * r)
  let d := footprintAngle r
  have hU0 : (0 : ℝ) < (U : ℝ) := by norm_num [U]
  have hU1 : (U : ℝ) < 1 := by norm_num [U]
  have ht := norm_add_le (q - b) b
  rw [sub_add_cancel, hq] at ht
  have ht' := norm_add_le (b - q) q
  rw [sub_add_cancel, hq, norm_sub_rev] at ht'
  have hlo : 1 - (U : ℝ) ≤ r := by dsimp [r]; linarith
  have hhi : r ≤ 1 + (U : ℝ) := by dsimp [r]; linarith
  have hr : 0 < r := by linarith
  have hX0 : 0 ≤ X := by
    apply div_nonneg
    · nlinarith [sq_nonneg r]
    · positivity
  have hX1 : X ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * r)).mpr
    have hp := mul_nonneg (by linarith : 0 ≤ (U : ℝ) - (r - 1))
      (by linarith : 0 ≤ (U : ℝ) + (r - 1))
    nlinarith
  have hd0 : 0 ≤ d := Real.arccos_nonneg X
  have hdhalf : d ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hX0
  have hdcos : Real.cos d = X := Real.cos_arccos (by linarith) hX1
  have hc : 2 * r * Real.cos d = 1 + r^2 - (U : ℝ)^2 := by
    rw [hdcos]
    dsimp [X]
    field_simp [ne_of_gt hr]
  have htrig := Real.sin_sq_add_cos_sq d
  have htrig' := congrArg (fun v : ℝ => (2 * r)^2 * v) htrig
  have hc' := congrArg (fun v : ℝ => v^2) hc
  have hsinSq : (Real.sin d)^2 ≤ (U : ℝ)^2 := by
    apply le_of_mul_le_mul_left ?_ (sq_pos_of_pos hr)
    nlinarith [sq_nonneg (r^2 + (U : ℝ)^2 - 1)]
  have hsin : Real.sin d ≤ (U : ℝ) := by
    nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi hd0 (by linarith)]
  have hda := Real.arcsin_le_arcsin hsin
  rw [Real.arcsin_sin (by linarith [Real.pi_pos]) hdhalf] at hda
  have hcap : Real.arcsin (U : ℝ) < Real.pi * (193 / 2000 : ℝ) := by
    simpa only [cast_U, arcTurnCap] using
      arcsin_lt_arc_cap hU0.le (by rw [cast_U])
  have hspan0 : 0 ≤ footprintSpan r := div_nonneg hd0 Real.pi_pos.le
  have hspanCap : footprintSpan r < (193 / 2000 : ℝ) := by
    apply (div_lt_iff₀ Real.pi_pos).mpr
    exact hda.trans_lt (by nlinarith)
  have he : Real.pi * footprintSpan r = d := by
    dsimp [footprintSpan, d]
    field_simp [ne_of_gt Real.pi_pos]
  refine ⟨hr, hd0, hdhalf, hspan0, hspanCap, ?_⟩
  change 1 + r^2 - 2 * Real.cos (Real.pi * footprintSpan r) * r ≤ (U : ℝ)^2
  rw [he]
  nlinarith

theorem responsibility_le_footprint {θ₀ θ₁ a : ℝ} (b : ℂ)
    (ha : 0 ≤ a ∧ a ≤ 1 / 2) (hgap : θ₁ - θ₀ = 2 * Real.pi * a)
    (h₀ : ‖pointComplex (circlePoint θ₀) - b‖ ≤ (U : ℝ))
    (h₁ : ‖pointComplex (circlePoint θ₁) - b‖ ≤ (U : ℝ)) :
    a ≤ footprintSpan ‖b‖ := by
  have hquad := two_circle_anchor_conditions b ha hgap h₀ h₁
  have hr := (footprint_properties (pointComplex_circle_norm θ₀) h₀).1
  have hX : (1 + ‖b‖^2 - (U : ℝ)^2) / (2 * ‖b‖) ≤ Real.cos (Real.pi * a) := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * ‖b‖)).mpr
    change 1 + ‖b‖^2 - 2 * Real.cos (Real.pi * a) * ‖b‖ ≤ (U : ℝ)^2 at hquad
    nlinarith
  have h := Real.arccos_le_arccos hX
  rw [Real.arccos_cos (mul_nonneg Real.pi_pos.le ha.1) (by nlinarith [Real.pi_pos])] at h
  apply (le_div_iff₀ Real.pi_pos).mpr
  simpa [footprintSpan, footprintAngle, mul_comm] using h

theorem anchor_angle_le_footprint {q b : ℂ} (hq : ‖q‖ = 1)
    (hrod : ‖q - b‖ ≤ (U : ℝ)) :
    angle q b ≤ footprintAngle ‖b‖ := by
  have hphys := footprint_properties hq hrod
  have hr := hphys.1
  have hs : ‖q - b‖^2 ≤ (U : ℝ)^2 := by
    nlinarith [norm_nonneg (q - b), show (0 : ℝ) ≤ (U : ℝ) by norm_num [U]]
  have he := norm_sub_sq_real q b
  rw [hq] at he
  have hX : (1 + ‖b‖^2 - (U : ℝ)^2) / (2 * ‖b‖) ≤
      ⟪q, b⟫ / (‖q‖ * ‖b‖) := by
    rw [hq, one_mul]
    rw [div_le_div_iff₀ (by positivity : 0 < 2 * ‖b‖) hr]
    have hi : 1 + ‖b‖^2 - (U : ℝ)^2 ≤ 2 * ⟪q, b⟫ := by linarith
    have hm := mul_le_mul_of_nonneg_right hi hr.le
    nlinarith
  exact Real.arccos_le_arccos hX

theorem owner_close_angle {x b : ℂ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ < (U : ℝ)) (hb : 2 * (U : ℝ) < ‖b‖)
    (hx : ‖x - b‖ ≤ 2 * ρ) :
    angle x b < Real.arcsin (2 * (U : ℝ) / ‖b‖) := by
  let s : ℝ := 2 * (U : ℝ) / ‖b‖
  have hU : (0 : ℝ) < (U : ℝ) := by norm_num [U]
  have hbn : 0 < ‖b‖ := by linarith
  have hs0 : 0 < s := div_pos (by positivity) hbn
  have hs1 : s < 1 := (div_lt_one hbn).mpr hb
  have hβ0 : 0 ≤ Real.arcsin s := by
    have h := Real.arcsin_le_arcsin hs0.le
    simpa using h
  have hβhalf := Real.arcsin_le_pi_div_two s
  have hsin : Real.sin (Real.arcsin s) = s := Real.sin_arcsin (by linarith) hs1.le
  have he : ‖b‖ * Real.sin (Real.arcsin s) = 2 * (U : ℝ) := by
    rw [hsin]
    dsimp [s]
    field_simp [ne_of_gt hbn]
  have hmargin : (2 * ρ)^2 < ‖b‖^2 * (Real.sin (Real.arcsin s))^2 := by
    have he' := congrArg (fun r : ℝ => r^2) he
    nlinarith
  exact angle_lt_of_close_sine x b (2 * ρ) (Real.arcsin s)
    (by positivity) (by linarith) hx hβ0 hβhalf hmargin

/-- Each real endpoint of an owner path lies in the common angular
window used by the route rows.  The difference is measured in the
origin-free owner chart, so this statement has no branch-cut ambiguity. -/
theorem endpoint_window {q x b : ℂ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ < (U : ℝ)) (hq : ‖q‖ = 1)
    (hqb : ‖q - b‖ ≤ ρ) (hxb : ‖x - b‖ ≤ 2 * ρ) :
    |Complex.arg (q / b) - Complex.arg (x / b)| ≤ Real.pi * ownerWindow ‖b‖ := by
  have hb := owner_norm_gt_two_U hq hρ hqb
  have hbn : 0 < ‖b‖ := by nlinarith [show (0 : ℝ) < (U : ℝ) by norm_num [U]]
  have hbne : b ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hbn)
  have hqne : q ≠ 0 := by intro he; rw [he, norm_zero] at hq; norm_num at hq
  have hxne : x ≠ 0 := by
    intro he
    rw [he, zero_sub, norm_neg] at hxb
    linarith
  have ha := anchor_angle_le_footprint hq (hqb.trans hρ.le)
  have hx := owner_close_angle hρ0 hρ hb hxb
  rw [Complex.angle_eq_abs_arg hqne hbne] at ha
  rw [Complex.angle_eq_abs_arg hxne hbne] at hx
  have ht := abs_sub (Complex.arg (q / b)) (Complex.arg (x / b))
  have he : Real.pi * ownerWindow ‖b‖ =
      footprintAngle ‖b‖ + Real.arcsin (2 * (U : ℝ) / ‖b‖) := by
    dsimp [ownerWindow, footprintSpan, radialValue]
    field_simp [ne_of_gt Real.pi_pos]
  rw [he]
  linarith

theorem g_window_price {p : Price} (hp : p ∈ actualPrices) (hkind : p.kind = .g)
    {θ₀ θ₁ a k : ℝ} (b : ℂ) (hk : 0 ≤ k) (hprice : (p.price : ℝ) = 1 + 2 * k)
    (ha : 0 ≤ a ∧ a ≤ 1 / 2) (hgap : θ₁ - θ₀ = 2 * Real.pi * a)
    (h₀ : ‖pointComplex (circlePoint θ₀) - b‖ ≤ (U : ℝ))
    (h₁ : ‖pointComplex (circlePoint θ₁) - b‖ ≤ (U : ℝ)) :
    ownerWindow ‖b‖ + 2 * k * a ≤ (p.upper : ℝ) := by
  have hs := footprint_properties (pointComplex_circle_norm θ₀) h₀
  have hbound := all_actual_prices hp
    (a := footprintSpan ‖b‖) (r := ‖b‖)
    (by simpa [hkind, domainEnd] using And.intro hs.2.2.2.1 hs.2.2.2.2.1.le)
    (by simpa [hkind] using hs.2.2.2.2.2)
  have haS := responsibility_le_footprint b ha hgap h₀ h₁
  have hm := mul_le_mul_of_nonneg_left haS (by positivity : 0 ≤ 2 * k)
  rw [hkind, hprice] at hbound
  dsimp [ownerWindow]
  linarith

theorem f_primitive {p : Price} (hp : p ∈ actualPrices) (hkind : p.kind = .f)
    {θ₀ θ₁ a ρ : ℝ} {x y : Point} (w b : ℂ)
    (hρ0 : 0 ≤ ρ) (hρ : ρ < (U : ℝ))
    (ha : 0 ≤ a ∧ a ≤ (193 / 2000 : ℝ))
    (hgap : θ₁ - θ₀ = 2 * Real.pi * a)
    (h₀ : ‖pointComplex (circlePoint θ₀) - b‖ ≤ ρ)
    (h₁ : ‖pointComplex (circlePoint θ₁) - b‖ ≤ ρ)
    (hx : ‖pointComplex x - w‖ ≤ ρ) (hy : ‖pointComplex y - w‖ ≤ ρ)
    (hw : ‖w - b‖ ≤ ρ) :
    signedIncrement x y / (2 * Real.pi) + (p.price : ℝ) * a ≤ (p.upper : ℝ) := by
  have hgeom := two_circle_anchor_conditions b
    ⟨ha.1, ha.2.trans (by norm_num)⟩ hgap (h₀.trans hρ.le) (h₁.trans hρ.le)
  have hprice := all_actual_prices hp (by simpa [hkind, domainEnd] using ha)
    (by simpa [hkind] using hgeom)
  have hrad := owner_norm_gt_two_U (pointComplex_circle_norm θ₀) hρ h₀
  have hδ := witness_increment_price hρ0 hρ hrad hx hy hw
  rw [hkind] at hprice
  linarith

theorem q_primitive {p : Price} (hp : p ∈ actualPrices) (hkind : p.kind = .q)
    {θ₀ θ₁ h ρ : ℝ} {x y : Point} (w b : ℂ)
    (hρ0 : 0 ≤ ρ) (hρ : ρ < (U : ℝ))
    (hh : 0 ≤ h ∧ h ≤ (2037 / 10000 : ℝ))
    (hgap : θ₁ - θ₀ = 2 * Real.pi * h)
    (hnear : ‖pointComplex (circlePoint θ₀) - b‖ ≤ ρ)
    (hfar : ‖pointComplex (circlePoint θ₁) - b‖ ≤ 3 * ρ)
    (hx : ‖pointComplex x - w‖ ≤ ρ) (hy : ‖pointComplex y - w‖ ≤ ρ)
    (hw : ‖w - b‖ ≤ ρ) :
    signedIncrement x y / (2 * Real.pi) + (p.price : ℝ) * h ≤ (p.upper : ℝ) := by
  have hgeom := ear_anchor_conditions b hgap (hnear.trans hρ.le)
    (hfar.trans (by linarith))
  have hprice := all_actual_prices hp (by simpa [hkind, domainEnd] using hh)
    (by simpa [hkind] using hgeom)
  have hrad := owner_norm_gt_two_U (pointComplex_circle_norm θ₀) hρ hnear
  have hδ := witness_increment_price hρ0 hρ hrad hx hy hw
  rw [hkind] at hprice
  change radialValue .f ‖b‖ + (p.price : ℝ) * h ≤ (p.upper : ℝ) at hprice
  linarith

theorem q_primitive_of_cos {p : Price} (hp : p ∈ actualPrices) (hkind : p.kind = .q)
    {θ₀ θ₁ h ρ : ℝ} {x y : Point} (w b : ℂ)
    (hρ0 : 0 ≤ ρ) (hρ : ρ < (U : ℝ))
    (hh : 0 ≤ h ∧ h ≤ (2037 / 10000 : ℝ))
    (hgap : Real.cos (θ₁ - θ₀) = Real.cos (2 * Real.pi * h))
    (hnear : ‖pointComplex (circlePoint θ₀) - b‖ ≤ ρ)
    (hfar : ‖pointComplex (circlePoint θ₁) - b‖ ≤ 3 * ρ)
    (hx : ‖pointComplex x - w‖ ≤ ρ) (hy : ‖pointComplex y - w‖ ≤ ρ)
    (hw : ‖w - b‖ ≤ ρ) :
    signedIncrement x y / (2 * Real.pi) + (p.price : ℝ) * h ≤ (p.upper : ℝ) := by
  have hgeom := ear_anchor_conditions_of_cos b hgap (hnear.trans hρ.le)
    (hfar.trans (by linarith))
  have hprice := all_actual_prices hp (by simpa [hkind, domainEnd] using hh)
    (by simpa [hkind] using hgeom)
  have hrad := owner_norm_gt_two_U (pointComplex_circle_norm θ₀) hρ hnear
  have hδ := witness_increment_price hρ0 hρ hrad hx hy hw
  rw [hkind] at hprice
  change radialValue .f ‖b‖ + (p.price : ℝ) * h ≤ (p.upper : ℝ) at hprice
  linarith

end
end DiskCovering.N17.Lower.Classification.ActualPrice

module

public import DiskCovering.N6.Lower.Classification.Path.AngleCap
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-!
The radial support function for one actual boundary arc.  The three-ear
consumer supplies the real arc and common-point geometry separately.
-/

namespace DiskCovering.N6.Lower.Classification.Star.StarProfile
open Root (a b boxRadius exactRoot_mem rCenter radius radius_lt_one radius_pos)

open Set
noncomputable section
set_option maxHeartbeats 2000000

def alphaMax : ℝ := Real.arcsin radius

def barrier (x : ℝ) : ℝ :=
  Real.cos x - Real.sqrt (radius ^ 2 - (Real.sin x) ^ 2)

private def radicand (x : ℝ) : ℝ := radius ^ 2 - (Real.sin x) ^ 2
private def support (x : ℝ) : ℝ := Real.cos x + Real.sqrt (radicand x)

private theorem star_radius_bounds : (277/500 : ℝ) < radius ∧ radius < 139/250 := by
  constructor
  · have h : (277/500 : ℝ) < (((rCenter-boxRadius : ℚ) : ℝ)) := by
      norm_num [rCenter, boxRadius]
    exact h.trans_le exactRoot_mem.2.2.2.2.1
  · have h : (((rCenter+boxRadius : ℚ) : ℝ)) < (139/250 : ℝ) := by
      norm_num [rCenter, boxRadius]
    exact exactRoot_mem.2.2.2.2.2.trans_lt h

theorem alphaMax_pos : 0 < alphaMax := by
  exact Real.arcsin_pos.mpr radius_pos

theorem alphaMax_lt_three_fifths : alphaMax < 3/5 := by
  have hsin := Real.sin_gt_sub_cube (x := (3/5 : ℝ)) (by norm_num)
  have hlt : (14/25 : ℝ) < Real.sin (3/5) := by nlinarith [hsin]
  have harg : (3/5 : ℝ) ∈ Ioc (-(Real.pi/2)) (Real.pi/2) := by
    constructor <;> linarith [Real.pi_gt_three]
  have hr : radius < (14/25 : ℝ) := by linarith [star_radius_bounds.2]
  exact (Real.arcsin_lt_iff_lt_sin' harg).mpr
    (lt_trans hr hlt)

theorem alphaMax_lt_pi_div_four : alphaMax < Real.pi/4 := by
  linarith [alphaMax_lt_three_fifths, Real.pi_gt_three]

theorem pi_div_six_lt_alphaMax : Real.pi/6 < alphaMax := by
  have harg : Real.pi/6 ∈ Ico (-(Real.pi/2)) (Real.pi/2) := by
    constructor <;> linarith [Real.pi_pos]
  apply (Real.lt_arcsin_iff_sin_lt' harg).mpr
  rw [Real.sin_pi_div_six]
  linarith [star_radius_bounds.1]

private theorem sin_bounds {x : ℝ} (hx : x ∈ Icc (0 : ℝ) alphaMax) :
    0 ≤ Real.sin x ∧ Real.sin x ≤ radius := by
  have hx' : x ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by
    constructor <;> linarith [hx.1, hx.2, alphaMax_lt_pi_div_four, Real.pi_pos]
  have hmax : alphaMax ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by
    constructor <;> linarith [alphaMax_pos, alphaMax_lt_pi_div_four, Real.pi_pos]
  have hs := Real.monotoneOn_sin hx' hmax hx.2
  have hsmax : Real.sin alphaMax = radius := by
    exact Real.sin_arcsin (by linarith [radius_pos] : -1 ≤ radius) radius_lt_one.le
  rw [hsmax] at hs
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by
    linarith [hx.2, alphaMax_lt_pi_div_four, Real.pi_pos]), hs⟩

private theorem radicand_nonneg {x : ℝ} (hx : x ∈ Icc (0 : ℝ) alphaMax) :
    0 ≤ radicand x := by
  obtain ⟨hs0, hsr⟩ := sin_bounds hx
  dsimp [radicand]
  nlinarith [radius_pos]

private theorem cos_pos {x : ℝ} (hx : x ∈ Icc (0 : ℝ) alphaMax) :
    0 < Real.cos x := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith [hx.1, hx.2, alphaMax_lt_pi_div_four, Real.pi_pos]

private theorem support_pos {x : ℝ} (hx : x ∈ Icc (0 : ℝ) alphaMax) :
    0 < support x := by
  dsimp [support]
  linarith [cos_pos hx, Real.sqrt_nonneg (radicand x)]

private theorem barrier_eq_div {x : ℝ} (hx : x ∈ Icc (0 : ℝ) alphaMax) :
    barrier x = (1-radius^2) / support x := by
  have hs := Real.sq_sqrt (radicand_nonneg hx)
  have hc := Real.sin_sq_add_cos_sq x
  have hn : support x ≠ 0 := ne_of_gt (support_pos hx)
  unfold barrier support radicand at *
  apply (eq_div_iff hn).2
  nlinarith [hs, hc]

/-- The actual radial support is increasing on the complete physical arc domain. -/
theorem barrier_monotone : MonotoneOn barrier (Icc (0 : ℝ) alphaMax) := by
  intro x hx y hy hxy
  have hcos : Real.cos y ≤ Real.cos x :=
    Real.antitoneOn_cos ⟨hx.1, by linarith [hx.2, alphaMax_lt_pi_div_four, Real.pi_pos]⟩
      ⟨hy.1, by linarith [hy.2, alphaMax_lt_pi_div_four, Real.pi_pos]⟩ hxy
  have hsin : Real.sin x ≤ Real.sin y := Real.monotoneOn_sin
    ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, alphaMax_lt_pi_div_four, Real.pi_pos]⟩
    ⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2, alphaMax_lt_pi_div_four, Real.pi_pos]⟩ hxy
  have hsx := (sin_bounds hx).1
  have hsy := (sin_bounds hy).1
  have hrad : radicand y ≤ radicand x := by
    dsimp [radicand]
    nlinarith
  have hroot := Real.sqrt_le_sqrt hrad
  have hsupport : support y ≤ support x := by
    dsimp [support]
    linarith
  have hnum : 0 ≤ 1-radius^2 := by nlinarith [star_radius_bounds.1, star_radius_bounds.2]
  rw [barrier_eq_div hx, barrier_eq_div hy]
  exact div_le_div_of_nonneg_left hnum (support_pos hy) hsupport

private theorem cos_double (x : ℝ) : Real.cos (2*x) = 1-2*(Real.sin x)^2 := by
  rw [Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq x]

private theorem support_concave : ConcaveOn ℝ (Icc (0 : ℝ) alphaMax) support := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxcos : x ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by
    constructor <;> linarith [hx.1, hx.2, alphaMax_lt_pi_div_four, Real.pi_pos]
  have hycos : y ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by
    constructor <;> linarith [hy.1, hy.2, alphaMax_lt_pi_div_four, Real.pi_pos]
  have hxcos2 : 2*x ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by
    constructor <;> linarith [hx.1, hx.2, alphaMax_lt_pi_div_four, Real.pi_pos]
  have hycos2 : 2*y ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by
    constructor <;> linarith [hy.1, hy.2, alphaMax_lt_pi_div_four, Real.pi_pos]
  have hc := strictConcaveOn_cos_Icc.concaveOn.2 hxcos hycos ha hb hab
  have hc2 := strictConcaveOn_cos_Icc.concaveOn.2 hxcos2 hycos2 ha hb hab
  simp only [smul_eq_mul] at hc hc2 ⊢
  have heq : a*(2*x)+b*(2*y) = 2*(a*x+b*y) := by ring
  rw [heq, cos_double, cos_double, cos_double] at hc2
  have hmass := congrArg (fun z : ℝ => z * radius^2) hab
  have hrad : a*radicand x+b*radicand y ≤ radicand (a*x+b*y) := by
    dsimp [radicand]
    nlinarith [hc2, hmass]
  have hroot := Real.strictConcaveOn_sqrt.concaveOn.2
    (radicand_nonneg hx) (radicand_nonneg hy) ha hb hab
  simp only [smul_eq_mul] at hroot
  have hrootmono := Real.sqrt_le_sqrt hrad
  dsimp [support]
  linarith

/-- Convexity is established on the whole interval, including the endpoint
where the square root vanishes. -/
theorem barrier_convex : ConvexOn ℝ (Icc (0 : ℝ) alphaMax) barrier := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hmix : a*x+b*y ∈ Icc (0 : ℝ) alphaMax := by
    have hx0 := mul_nonneg ha hx.1
    have hy0 := mul_nonneg hb hy.1
    have hxhi := mul_nonneg ha (sub_nonneg.mpr hx.2)
    have hyhi := mul_nonneg hb (sub_nonneg.mpr hy.2)
    have hmass := congrArg (fun z : ℝ => z * alphaMax) hab
    constructor <;> nlinarith
  have hcx := support_pos hx
  have hcy := support_pos hy
  have hmixpos : 0 < a*support x+b*support y := by
    by_cases ha0 : a = 0
    · subst a
      have : b = 1 := by linarith
      subst b
      simpa using hcy
    · have : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hm := mul_pos this hcx
      have hn := mul_nonneg hb hcy.le
      linarith
  have hs := support_concave.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hs
  have hinv : ConvexOn ℝ (Ioi (0 : ℝ)) (fun t : ℝ => t⁻¹) := by
    simpa only [zpow_neg_one] using
      (strictConvexOn_zpow (m := (-1 : ℤ)) (by decide) (by decide)).convexOn
  have hj := hinv.2 hcx hcy ha hb hab
  simp only [smul_eq_mul] at hj
  have hrec : (support (a*x+b*y))⁻¹ ≤ (a*support x+b*support y)⁻¹ :=
    (inv_le_inv₀ (support_pos hmix) hmixpos).2 hs
  have hnum : 0 ≤ 1-radius^2 := by nlinarith [star_radius_bounds.1, star_radius_bounds.2]
  have hres := mul_le_mul_of_nonneg_left (le_trans hrec hj) hnum
  simp only [smul_eq_mul]
  rw [barrier_eq_div hmix, barrier_eq_div hx, barrier_eq_div hy]
  simp only [div_eq_mul_inv]
  nlinarith [hres]

/-- The exact root box gives a strict radial obstruction at the average
central half-arc forced by the three-ear angle budget. -/
theorem barrier_threshold : radius < barrier (Real.pi/3-alphaMax) := by
  let A := Real.pi/3-alphaMax
  have hA0 : 0 ≤ A := by
    dsimp [A]
    linarith [alphaMax_lt_pi_div_four, Real.pi_pos]
  have hAle : A ≤ alphaMax := by
    dsimp [A]
    linarith [pi_div_six_lt_alphaMax]
  have hA : A ∈ Icc (0 : ℝ) alphaMax := ⟨hA0, hAle⟩
  have hrad : 0 ≤ radius^2-(Real.sin A)^2 := by
    simpa [radicand] using radicand_nonneg hA
  have hzsq := Real.sq_sqrt hrad
  have hz0 := Real.sqrt_nonneg (radius^2-(Real.sin A)^2)
  have hsqr : (Real.sqrt (1-radius^2))^2 = 1-radius^2 :=
    Real.sq_sqrt (by nlinarith [star_radius_bounds.1, star_radius_bounds.2])
  have hsqrt0 := Real.sqrt_nonneg (1-radius^2)
  have hsqrt_hi : Real.sqrt (1-radius^2) < (833/1000 : ℝ) := by
    nlinarith [star_radius_bounds.1, star_radius_bounds.2]
  have hsqrt_lo : radius < Real.sqrt (1-radius^2) := by
    nlinarith [star_radius_bounds.1, star_radius_bounds.2]
  have hs3 : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs30 := Real.sqrt_nonneg (3 : ℝ)
  have hs3hi : Real.sqrt 3 < (1733/1000 : ℝ) := by nlinarith
  have hp1 : radius*Real.sqrt (1-radius^2) ≤ (139/250 : ℝ)*(833/1000) :=
    mul_le_mul star_radius_bounds.2.le hsqrt_hi.le hsqrt0 (by norm_num)
  have hr2 : radius^2 ≤ (139/250 : ℝ)^2 := by
    nlinarith [star_radius_bounds.1, star_radius_bounds.2]
  have hp2 : Real.sqrt 3 * radius^2 ≤ (1733/1000 : ℝ)*(139/250)^2 :=
    mul_le_mul hs3hi.le hr2 (sq_nonneg radius) (by norm_num)
  have hsum : radius*Real.sqrt (1-radius^2)+Real.sqrt 3*radius^2 < 1 := by
    nlinarith [hp1, hp2]
  have hformula : Real.cos A =
      (Real.sqrt (1-radius^2)+Real.sqrt 3*radius)/2 := by
    dsimp [A, alphaMax]
    rw [Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three,
      Real.cos_arcsin, Real.sin_arcsin (by linarith [radius_pos]) radius_lt_one.le]
    ring
  have hcos : 2*radius*Real.cos A < 1 := by
    rw [hformula]
    nlinarith [hsum]
  have hcosB : Real.cos alphaMax ≤ Real.cos A := Real.antitoneOn_cos
    ⟨hA0, by linarith [hAle, alphaMax_lt_pi_div_four, Real.pi_pos]⟩
    ⟨alphaMax_pos.le, by linarith [alphaMax_lt_pi_div_four, Real.pi_pos]⟩ hAle
  have hB : Real.cos alphaMax = Real.sqrt (1-radius^2) := by
    exact Real.cos_arcsin radius
  rw [hB] at hcosB
  have hcr : 0 < Real.cos A-radius := by linarith [hsqrt_lo, hcosB]
  have hcircle := Real.sin_sq_add_cos_sq A
  have hsq : (Real.sqrt (radius^2-(Real.sin A)^2))^2 < (Real.cos A-radius)^2 := by
    nlinarith [hzsq, hcircle, hcos]
  dsimp [barrier]
  nlinarith [hsq]

end
end DiskCovering.N6.Lower.Classification.Star.StarProfile

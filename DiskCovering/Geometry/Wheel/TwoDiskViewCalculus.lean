module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Tactic

@[expose] public section

/-!

Actual calculus of g_r(x)=asin(sin(x/2)/r), the view-angle term in the
two-circle touching reduction. The first and second derivatives are proved;
convexity includes both endpoints by continuity. Attaching this function to
an actual circle configuration remains a separate geometric statement.
-/

namespace DiskCovering.Geometry.Wheel.TwoDiskViewCalculus
noncomputable section

def view (r x : ℝ) : ℝ := Real.arcsin (Real.sin (x / 2) / r)

def viewFirst (r x : ℝ) : ℝ :=
  Real.cos (x / 2) / (2 * Real.sqrt (r ^ 2 - (Real.sin (x / 2)) ^ 2))

def viewSecond (r x : ℝ) : ℝ :=
  (1 - r ^ 2) * Real.sin (x / 2) /
    (4 * (Real.sqrt (r ^ 2 - (Real.sin (x / 2)) ^ 2)) ^ 3)

private theorem scaled_sqrt {r s : ℝ} (hr0 : 0 < r) (hs : s ^ 2 < r ^ 2) :
    r * Real.sqrt (1 - (s / r) ^ 2) = Real.sqrt (r ^ 2 - s ^ 2) := by
  have hrne := ne_of_gt hr0
  have hsr : -r < s ∧ s < r := by constructor <;> nlinarith
  have hx : -1 < s / r ∧ s / r < 1 := by
    constructor
    · exact (lt_div_iff₀ hr0).2 (by linarith [hsr.1])
    · exact (div_lt_iff₀ hr0).2 (by linarith [hsr.2])
  have hxrad : 0 ≤ 1 - (s / r) ^ 2 := by nlinarith [hx.1, hx.2]
  have hqrad : 0 ≤ r ^ 2 - s ^ 2 := sub_nonneg.mpr hs.le
  have hnorm : r ^ 2 * (1 - (s / r) ^ 2) = r ^ 2 - s ^ 2 := by
    field_simp [hrne]
  have hsq : (r * Real.sqrt (1 - (s / r) ^ 2)) ^ 2 =
      (Real.sqrt (r ^ 2 - s ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hxrad, Real.sq_sqrt hqrad]
    exact hnorm
  have hleft0 : 0 ≤ r * Real.sqrt (1 - (s / r) ^ 2) := by positivity
  have hright0 := Real.sqrt_nonneg (r ^ 2 - s ^ 2)
  nlinarith

theorem hasDerivAt_view {r x : ℝ} (hr0 : 0 < r)
    (hrad : (Real.sin (x / 2)) ^ 2 < r ^ 2) :
    HasDerivAt (view r) (viewFirst r x) x := by
  let s := Real.sin (x / 2)
  let c := Real.cos (x / 2)
  let q := Real.sqrt (r ^ 2 - s ^ 2)
  let w := Real.sqrt (1 - (s / r) ^ 2)
  have hrne : r ≠ 0 := ne_of_gt hr0
  have hqpos : 0 < q := Real.sqrt_pos.2 (sub_pos.mpr hrad)
  have hqne : q ≠ 0 := ne_of_gt hqpos
  have hsr : -r < s ∧ s < r := by constructor <;> nlinarith [hrad]
  have hx : -1 < s / r ∧ s / r < 1 := by
    constructor
    · exact (lt_div_iff₀ hr0).2 (by linarith [hsr.1])
    · exact (div_lt_iff₀ hr0).2 (by linarith [hsr.2])
  have hwpos : 0 < w := Real.sqrt_pos.2 (by nlinarith [hx.1, hx.2])
  have hwne : w ≠ 0 := ne_of_gt hwpos
  have hscale : r * w = q := scaled_sqrt hr0 hrad
  have hhalf : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x := by
    simpa using (hasDerivAt_id x).div_const 2
  have hs : HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (c / 2) x := by
    convert hhalf.sin using 1
    dsimp [c]; ring
  have hy := hs.div_const r
  have ha := (Real.hasDerivAt_arcsin
    (ne_of_gt hx.1) (ne_of_lt hx.2)).comp x hy
  have heq : (1 / w) * (c / 2 / r) = c / (2 * q) := by
    rw [← hscale]
    field_simp [hrne, hwne]
  convert ha using 1 <;> try rfl
  exact heq.symm

private theorem second_algebra {r s c q : ℝ}
    (hq : q ≠ 0) (hq2 : q ^ 2 = r ^ 2 - s ^ 2) (hcirc : s ^ 2 + c ^ 2 = 1) :
    ((-s / 2) * (2 * q) - c * (2 * (-(s * c) / (2 * q)))) / (2 * q) ^ 2 =
      (1 - r ^ 2) * s / (4 * q ^ 3) := by
  have hid : c ^ 2 - q ^ 2 = 1 - r ^ 2 := by linarith
  calc
    _ = s * (c ^ 2 - q ^ 2) / (4 * q ^ 3) := by field_simp [hq]; ring
    _ = _ := by rw [hid]; ring

theorem hasDerivAt_viewFirst {r x : ℝ}
    (hrad : (Real.sin (x / 2)) ^ 2 < r ^ 2) :
    HasDerivAt (viewFirst r) (viewSecond r x) x := by
  let s := Real.sin (x / 2)
  let c := Real.cos (x / 2)
  let q := Real.sqrt (r ^ 2 - s ^ 2)
  have hqpos : 0 < q := Real.sqrt_pos.2 (sub_pos.mpr hrad)
  have hqne : q ≠ 0 := ne_of_gt hqpos
  have hq2 : q ^ 2 = r ^ 2 - s ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hrad.le)
  have hhalf : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x := by
    simpa using (hasDerivAt_id x).div_const 2
  have hs : HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (c / 2) x := by
    convert hhalf.sin using 1
    dsimp [c]; ring
  have hc : HasDerivAt (fun t : ℝ => Real.cos (t / 2)) (-s / 2) x := by
    convert hhalf.cos using 1
    dsimp [s]; ring
  have hradD : HasDerivAt (fun t : ℝ => r ^ 2 - (Real.sin (t / 2)) ^ 2)
      (-(s * c)) x := by
    convert (hasDerivAt_const x (r ^ 2)).sub (hs.pow 2) using 1
    dsimp [s]
    ring
  have hqD : HasDerivAt (fun t : ℝ => Real.sqrt (r ^ 2 - (Real.sin (t / 2)) ^ 2))
      (-(s * c) / (2 * q)) x := by
    convert hradD.sqrt (ne_of_gt (sub_pos.mpr hrad)) using 1
  have hfull := hc.div (hqD.const_mul 2) (mul_ne_zero (by norm_num) hqne)
  convert hfull using 1 <;> try rfl
  exact (second_algebra hqne hq2 (Real.sin_sq_add_cos_sq (x / 2))).symm

theorem continuous_view (r : ℝ) : Continuous (view r) := by fun_prop [view]

theorem view_zero (r : ℝ) : view r 0 = 0 := by simp [view]

theorem view_endpoint {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    view r (2 * Real.arcsin r) = Real.pi / 2 := by
  unfold view
  rw [show (2 * Real.arcsin r) / 2 = Real.arcsin r by ring,
    Real.sin_arcsin (by linarith : -1 ≤ r) hr1, div_self (ne_of_gt hr0), Real.arcsin_one]

private theorem interior_bounds {r x : ℝ} (hr0 : 0 < r) (hrhalf : r < 1 / 2)
    (hx : x ∈ interior (Set.Icc (0 : ℝ) (2 * Real.arcsin r))) :
    0 < Real.sin (x / 2) ∧ 0 < Real.cos (x / 2) ∧
      (Real.sin (x / 2)) ^ 2 < r ^ 2 := by
  have hx' : 0 < x ∧ x < 2 * Real.arcsin r := by simpa only [interior_Icc, Set.mem_Ioo] using hx
  have hhalf0 : 0 < x / 2 := by linarith
  have hhalfA : x / 2 < Real.arcsin r := by linarith
  have hhalfpi := Real.arcsin_le_pi_div_two r
  have hanglepi : x / 2 < Real.pi / 2 := hhalfA.trans_le hhalfpi
  have hs0 := Real.sin_pos_of_pos_of_lt_pi hhalf0 (by linarith [Real.pi_pos])
  have hc0 := Real.cos_pos_of_mem_Ioo
    (show x / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [Real.pi_pos], hanglepi⟩)
  have hslt : Real.sin (x / 2) < r := by
    have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ x / 2) hhalfpi hhalfA
    simpa only [Real.sin_arcsin (by linarith : -1 ≤ r) (by linarith : r ≤ 1)] using h
  exact ⟨hs0, hc0, by nlinarith⟩

theorem view_convexOn {r : ℝ} (hr0 : 0 < r) (hrhalf : r < 1 / 2) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) (2 * Real.arcsin r)) (view r) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (continuous_view r).continuousOn
    (fun x hx => (hasDerivAt_view hr0 (interior_bounds hr0 hrhalf hx).2.2).hasDerivWithinAt)
    (fun x hx => (hasDerivAt_viewFirst (interior_bounds hr0 hrhalf hx).2.2).hasDerivWithinAt)
  intro x hx
  obtain ⟨hs, _, hrad⟩ := interior_bounds hr0 hrhalf hx
  have hnum : 0 ≤ 1 - r ^ 2 := by nlinarith
  unfold viewSecond
  positivity

theorem view_midpoint_le {r x y : ℝ} (hr0 : 0 < r) (hrhalf : r < 1 / 2)
    (hx : x ∈ Set.Icc (0 : ℝ) (2 * Real.arcsin r))
    (hy : y ∈ Set.Icc (0 : ℝ) (2 * Real.arcsin r)) :
    2 * view r ((x + y) / 2) ≤ view r x + view r y := by
  have hj := (view_convexOn hr0 hrhalf).2 hx hy
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid : view r ((x + y) / 2) ≤ (view r x + view r y) / 2 := by
    have harg : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = (x + y) / 2 := by
      simp only [smul_eq_mul]
      ring
    have hval : (1 / 2 : ℝ) • view r x + (1 / 2 : ℝ) • view r y =
        (view r x + view r y) / 2 := by
      simp only [smul_eq_mul]
      ring
    rw [harg, hval] at hj
    exact hj
  linarith

end
end DiskCovering.Geometry.Wheel.TwoDiskViewCalculus

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Tactic

@[expose] public section

/-!

Actual calculus for the two-disk common-point radial envelope
  h_r(t) = cos(t/2) - 2 cos(t/4) sqrt(r^2-sin(t/4)^2).
The first and second derivatives are proved in their nonnegative square-factor
forms. Closed-interval monotonicity and convexity use continuity at both ends;
no derivative at the zero-square-root endpoint is asserted.

The continuous geometric maximization that attaches this envelope to two
actual circle intersections is a separate, explicitly open transport lemma.
-/

namespace DiskCovering.Geometry.Wheel.TwoDiskArcCalculus
noncomputable section

def height (r t : ℝ) : ℝ :=
  Real.cos (t / 2) - 2 * Real.cos (t / 4) *
    Real.sqrt (r ^ 2 - (Real.sin (t / 4)) ^ 2)

def heightFirst (r t : ℝ) : ℝ :=
  let s := Real.sin (t / 4)
  let c := Real.cos (t / 4)
  let q := Real.sqrt (r ^ 2 - s ^ 2)
  s * (c - q) ^ 2 / (2 * q)

def heightSecond (r t : ℝ) : ℝ :=
  let s := Real.sin (t / 4)
  let c := Real.cos (t / 4)
  let q := Real.sqrt (r ^ 2 - s ^ 2)
  (c - q) ^ 2 * (c * r ^ 2 + 2 * s ^ 2 * q) / (8 * q ^ 3)

private theorem first_algebra {s c q : ℝ} (hq : q ≠ 0) :
    -(2 * s * c) / 2 -
      2 * ((-s / 4) * q + c * (-(s * c) / (4 * q))) =
      s * (c - q) ^ 2 / (2 * q) := by
  field_simp [hq]
  ring

private theorem second_algebra {r s c q : ℝ}
    (hq : q ≠ 0) (hq2 : q ^ 2 = r ^ 2 - s ^ 2) :
    (((c / 4) * (c - q) ^ 2 +
        s * (2 * (c - q) * (-s / 4 - (-(s * c) / (4 * q))))) * (2 * q) -
      (s * (c - q) ^ 2) * (2 * (-(s * c) / (4 * q)))) / (2 * q) ^ 2 =
      (c - q) ^ 2 * (c * r ^ 2 + 2 * s ^ 2 * q) / (8 * q ^ 3) := by
  calc
    _ = (c - q) ^ 2 * (c * (q ^ 2 + s ^ 2) + 2 * s ^ 2 * q) /
        (8 * q ^ 3) := by
      field_simp [hq]
      ring
    _ = _ := by rw [hq2]; ring

theorem hasDerivAt_height {r t : ℝ}
    (hrad : (Real.sin (t / 4)) ^ 2 < r ^ 2) :
    HasDerivAt (height r) (heightFirst r t) t := by
  let s := Real.sin (t / 4)
  let c := Real.cos (t / 4)
  let q := Real.sqrt (r ^ 2 - s ^ 2)
  have hqpos : 0 < q := Real.sqrt_pos.2 (sub_pos.mpr hrad)
  have hqne : q ≠ 0 := ne_of_gt hqpos
  have hquarter : HasDerivAt (fun x : ℝ => x / 4) (1 / 4) t := by
    simpa using (hasDerivAt_id t).div_const 4
  have hhalf : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := by
    simpa using (hasDerivAt_id t).div_const 2
  have hs : HasDerivAt (fun x : ℝ => Real.sin (x / 4)) (c / 4) t := by
    convert hquarter.sin using 1
    dsimp [c]; ring
  have hc : HasDerivAt (fun x : ℝ => Real.cos (x / 4)) (-s / 4) t := by
    convert hquarter.cos using 1
    dsimp [s]
    ring
  have hradD : HasDerivAt (fun x : ℝ => r ^ 2 - (Real.sin (x / 4)) ^ 2)
      (-(s * c) / 2) t := by
    convert (hasDerivAt_const t (r ^ 2)).sub (hs.pow 2) using 1
    dsimp [s]
    ring
  have hqD : HasDerivAt
      (fun x : ℝ => Real.sqrt (r ^ 2 - (Real.sin (x / 4)) ^ 2))
      (-(s * c) / (4 * q)) t := by
    convert hradD.sqrt (ne_of_gt (sub_pos.mpr hrad)) using 1
    dsimp [q, s]
    ring
  have hsin : Real.sin (t / 2) = 2 * s * c := by
    rw [show t / 2 = 2 * (t / 4) by ring, Real.sin_two_mul]
  have hfull := hhalf.cos.sub ((hc.mul hqD).const_mul 2)
  convert hfull using 1
  · funext x
    dsimp [height]
    ring
  · dsimp [heightFirst]
    rw [hsin]
    convert (first_algebra hqne).symm using 1
    ring

theorem hasDerivAt_heightFirst {r t : ℝ}
    (hrad : (Real.sin (t / 4)) ^ 2 < r ^ 2) :
    HasDerivAt (heightFirst r) (heightSecond r t) t := by
  let s := Real.sin (t / 4)
  let c := Real.cos (t / 4)
  let q := Real.sqrt (r ^ 2 - s ^ 2)
  have hqpos : 0 < q := Real.sqrt_pos.2 (sub_pos.mpr hrad)
  have hqne : q ≠ 0 := ne_of_gt hqpos
  have hq2 : q ^ 2 = r ^ 2 - s ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hrad.le)
  have hquarter : HasDerivAt (fun x : ℝ => x / 4) (1 / 4) t := by
    simpa using (hasDerivAt_id t).div_const 4
  have hs : HasDerivAt (fun x : ℝ => Real.sin (x / 4)) (c / 4) t := by
    convert hquarter.sin using 1
    dsimp [c]; ring
  have hc : HasDerivAt (fun x : ℝ => Real.cos (x / 4)) (-s / 4) t := by
    convert hquarter.cos using 1
    dsimp [s]
    ring
  have hradD : HasDerivAt (fun x : ℝ => r ^ 2 - (Real.sin (x / 4)) ^ 2)
      (-(s * c) / 2) t := by
    convert (hasDerivAt_const t (r ^ 2)).sub (hs.pow 2) using 1
    dsimp [s]
    ring
  have hqD : HasDerivAt
      (fun x : ℝ => Real.sqrt (r ^ 2 - (Real.sin (x / 4)) ^ 2))
      (-(s * c) / (4 * q)) t := by
    convert hradD.sqrt (ne_of_gt (sub_pos.mpr hrad)) using 1
    dsimp [q, s]
    ring
  have hnum := hs.mul ((hc.sub hqD).pow 2)
  have hden := hqD.const_mul 2
  have hfull := hnum.div hden (mul_ne_zero (by norm_num) hqne)
  convert hfull using 1 <;> try rfl
  dsimp [heightSecond]
  convert (second_algebra hqne hq2).symm using 1
  ring

/-- The real square root is continuous even at the terminal zero. -/
theorem continuous_height (r : ℝ) : Continuous (height r) := by
  fun_prop [height]

/-- Increasing the physical covering-circle radius weakens the radial
obstruction. This comparison does not require differentiating in r. -/
theorem height_antitone_radius {r R t : ℝ}
    (hr0 : 0 ≤ r) (hrR : r ≤ R) (hc : 0 ≤ Real.cos (t/4)) :
    height R t ≤ height r t := by
  have hsq : r^2 ≤ R^2 := by
    have h := mul_nonneg (sub_nonneg.mpr hrR) (show 0 ≤ R+r by linarith)
    nlinarith [h]
  have hroot := Real.sqrt_le_sqrt
    (sub_le_sub_right hsq ((Real.sin (t/4))^2))
  have hm := mul_le_mul_of_nonneg_left hroot (show 0 ≤ 2*Real.cos (t/4) by positivity)
  unfold height
  linarith

theorem domain_mono_radius {r R t : ℝ} (hrR : r ≤ R)
    (ht : t ∈ Set.Icc (0 : ℝ) (4*Real.arcsin r)) :
    t ∈ Set.Icc (0 : ℝ) (4*Real.arcsin R) := by
  have h := Real.arcsin_le_arcsin hrR
  exact ⟨ht.1, by linarith [ht.2]⟩

/-- The form used after choosing a generic physical radius tau below the
target radius R, with the centers and their Voronoi diagram kept fixed. -/
theorem height_compare_on_domain {r R t : ℝ}
    (hr0 : 0 ≤ r) (hrR : r ≤ R)
    (ht : t ∈ Set.Icc (0 : ℝ) (4*Real.arcsin r)) :
    height R t ≤ height r t := by
  have ha := Real.arcsin_le_pi_div_two r
  have harg : t/4 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) :=
    ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
  exact height_antitone_radius hr0 hrR (Real.cos_nonneg_of_mem_Icc harg)

theorem height_zero {r : ℝ} (hr0 : 0 ≤ r) : height r 0 = 1 - 2 * r := by
  simp [height, Real.sqrt_sq_eq_abs, abs_of_nonneg hr0]

theorem height_endpoint {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    height r (4 * Real.arcsin r) = 1 - 2 * r ^ 2 := by
  have hs := Real.sin_arcsin (by linarith : -1 ≤ r) hr1
  have hfour : (4 * Real.arcsin r) / 4 = Real.arcsin r := by ring
  have htwo : (4 * Real.arcsin r) / 2 = 2 * Real.arcsin r := by ring
  rw [height, hfour, htwo, hs, sub_self, Real.sqrt_zero, mul_zero, sub_zero]
  have hc := Real.cos_two_mul (Real.arcsin r)
  have hcircle := Real.sin_sq_add_cos_sq (Real.arcsin r)
  rw [hs] at hcircle
  nlinarith [hc, hcircle]

private theorem interior_bounds {r t : ℝ}
    (hr0 : 0 < r) (hrhalf : r < 1 / 2)
    (ht : t ∈ interior (Set.Icc (0 : ℝ) (4 * Real.arcsin r))) :
    0 < Real.sin (t / 4) ∧ 0 < Real.cos (t / 4) ∧
      (Real.sin (t / 4)) ^ 2 < r ^ 2 := by
  have ht' : 0 < t ∧ t < 4 * Real.arcsin r := by
    simpa only [interior_Icc, Set.mem_Ioo] using ht
  have hquarter0 : 0 < t / 4 := by linarith
  have hquarterA : t / 4 < Real.arcsin r := by linarith
  have hhalfpi := Real.arcsin_le_pi_div_two r
  have hquarterPi : t / 4 < Real.pi / 2 := hquarterA.trans_le hhalfpi
  have hs0 : 0 < Real.sin (t / 4) :=
    Real.sin_pos_of_pos_of_lt_pi hquarter0 (by linarith [Real.pi_pos])
  have hc0 : 0 < Real.cos (t / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hquarterPi⟩
  have hslt : Real.sin (t / 4) < r := by
    have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(Real.pi/2) ≤ t/4) hhalfpi hquarterA
    simpa only [Real.sin_arcsin (by linarith : -1 ≤ r) (by linarith : r ≤ 1)] using h
  exact ⟨hs0, hc0, by nlinarith [hslt, hs0, hr0]⟩

theorem heightFirst_nonneg {r t : ℝ} (hs0 : 0 ≤ Real.sin (t / 4)) :
    0 ≤ heightFirst r t := by
  unfold heightFirst
  positivity

theorem heightSecond_pos {r t : ℝ}
    (hr0 : 0 < r) (hrhalf : r < 1 / 2)
    (ht : t ∈ interior (Set.Icc (0 : ℝ) (4 * Real.arcsin r))) :
    0 < heightSecond r t := by
  obtain ⟨hs0, hc0, hrad⟩ := interior_bounds hr0 hrhalf ht
  let s := Real.sin (t / 4)
  let c := Real.cos (t / 4)
  let q := Real.sqrt (r ^ 2 - s ^ 2)
  have hqpos : 0 < q := Real.sqrt_pos.2 (sub_pos.mpr hrad)
  have hq2 : q ^ 2 = r ^ 2 - s ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hrad.le)
  have hcircle : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hcq : 0 < c - q := by
    have hr1 : r ^ 2 < 1 := by nlinarith [hr0, hrhalf]
    nlinarith [hc0, hqpos, hq2, hcircle, hr1]
  change 0 < (c - q) ^ 2 * (c * r ^ 2 + 2 * s ^ 2 * q) / (8 * q ^ 3)
  positivity

/-- Full closed-interval monotonicity, including both endpoints. -/
theorem height_monotoneOn {r : ℝ} (hr0 : 0 < r) (hrhalf : r < 1 / 2) :
    MonotoneOn (height r) (Set.Icc (0 : ℝ) (4 * Real.arcsin r)) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (continuous_height r).continuousOn
    (fun t ht => (hasDerivAt_height (interior_bounds hr0 hrhalf ht).2.2).hasDerivWithinAt)
  intro t ht
  exact heightFirst_nonneg (interior_bounds hr0 hrhalf ht).1.le

/-- Convexity on the entire geometric domain, without an assumed calculus oracle. -/
theorem height_convexOn {r : ℝ} (hr0 : 0 < r) (hrhalf : r < 1 / 2) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) (4 * Real.arcsin r)) (height r) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (continuous_height r).continuousOn
    (fun t ht => (hasDerivAt_height (interior_bounds hr0 hrhalf ht).2.2).hasDerivWithinAt)
    (fun t ht => (hasDerivAt_heightFirst (interior_bounds hr0 hrhalf ht).2.2).hasDerivWithinAt)
  intro t ht
  exact (heightSecond_pos hr0 hrhalf ht).le

theorem height_pos {r t : ℝ} (hr0 : 0 < r) (hrhalf : r < 1 / 2)
    (ht : t ∈ Set.Icc (0 : ℝ) (4 * Real.arcsin r)) : 0 < height r t := by
  have ha0 : 0 ≤ Real.arcsin r := by
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin hr0.le
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (4 * Real.arcsin r) := ⟨le_rfl, by positivity⟩
  have hm := height_monotoneOn hr0 hrhalf h0mem ht ht.1
  rw [height_zero hr0.le] at hm
  linarith

/-- The exact convexity-and-budget step used for two disjoint pairs of
boundary disks. No pointwise radius estimate is replaced by a symmetric input. -/
theorem height_sum_lower {r x y z : ℝ}
    (hr0 : 0 < r) (hrhalf : r < 1 / 2)
    (hx : x ∈ Set.Icc (0 : ℝ) (4 * Real.arcsin r))
    (hy : y ∈ Set.Icc (0 : ℝ) (4 * Real.arcsin r))
    (hz : z ∈ Set.Icc (0 : ℝ) (4 * Real.arcsin r))
    (hbudget : 2 * z ≤ x + y) :
    2 * height r z ≤ height r x + height r y := by
  have hmidmem : (x + y) / 2 ∈ Set.Icc (0 : ℝ) (4 * Real.arcsin r) := by
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hmono := height_monotoneOn hr0 hrhalf hz hmidmem (by linarith)
  have hjensen := (height_convexOn hr0 hrhalf).2 hx hy
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ) + 1/2 = 1)
  have hmid : height r ((x+y)/2) ≤ (height r x + height r y)/2 := by
    have harg : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = (x + y) / 2 := by
      simp only [smul_eq_mul]
      ring
    have hval : (1 / 2 : ℝ) • height r x + (1 / 2 : ℝ) • height r y =
        (height r x + height r y) / 2 := by
      simp only [smul_eq_mul]
      ring
    rw [harg, hval] at hjensen
    exact hjensen
  linarith

end
end DiskCovering.Geometry.Wheel.TwoDiskArcCalculus

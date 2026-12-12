module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityRadialTwoSevenths
public import DiskCovering.Energy.SupportCapacity.SupportCapacity
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

/-!
# Full-domain concavity of F and G

Every derivative below is a derivative of the actual real function.  The
inner curvature theorem comes from `RadialCalculus`, and the outer curvature
comparison is a rational inequality with a positive-denominator proof.
-/

namespace DiskCovering.Energy.SupportCapacity.CapacityCalculus

open DiskCovering.Energy.SupportCapacity.RadialCalculus

noncomputable section

def outer (b z : ℝ) : ℝ := Real.arcsin (b / z) / Real.pi
def outerFirst (b z : ℝ) : ℝ :=
  -b / (Real.pi * z * Real.sqrt (z ^ 2 - b ^ 2))
def outerSecond (b z : ℝ) : ℝ :=
  b * (2 * z ^ 2 - b ^ 2) /
    (Real.pi * z ^ 2 * Real.sqrt (z ^ 2 - b ^ 2) ^ 3)

/-- The outer formulas are the zero-shift instance of the maintained
profile provider.  All derivative proofs below call that provider. -/
theorem outer_eq_profile (b z : ℝ) : outer b z = DiskCovering.Energy.SupportCapacity.profile 0 b z := by
  simp only [outer, DiskCovering.Energy.SupportCapacity.profile, sub_zero]

theorem outerFirst_eq_profileFirst (b z : ℝ) :
    outerFirst b z = DiskCovering.Energy.SupportCapacity.profileFirst 0 b z := by
  simp only [outerFirst, DiskCovering.Energy.SupportCapacity.profileFirst, DiskCovering.Energy.SupportCapacity.profileRoot, sub_zero]

theorem hasDerivAt_outer {b z : ℝ} (hb : 0 < b) (hbz : b < z) :
    HasDerivAt (outer b) (outerFirst b z) z := by
  have h := DiskCovering.Energy.SupportCapacity.hasDerivAt_profile (j := 0) hb (by simpa using hbz)
  have hf : DiskCovering.Energy.SupportCapacity.profile 0 b = outer b := by
    funext x
    simp [DiskCovering.Energy.SupportCapacity.profile, outer]
  rw [hf] at h
  simpa only [DiskCovering.Energy.SupportCapacity.profileFirst, DiskCovering.Energy.SupportCapacity.profileRoot,
    sub_zero, outerFirst] using h

theorem hasDerivAt_outerFirst {b z : ℝ} (hb : 0 < b) (hbz : b < z) :
    HasDerivAt (outerFirst b) (outerSecond b z) z := by
  have h := DiskCovering.Energy.SupportCapacity.hasDerivAt_profileFirst (j := 0) hb (by simpa using hbz)
  have hf : DiskCovering.Energy.SupportCapacity.profileFirst 0 b = outerFirst b := by
    funext x
    simp [DiskCovering.Energy.SupportCapacity.profileFirst, DiskCovering.Energy.SupportCapacity.profileRoot, outerFirst]
  rw [hf] at h
  have hz : z ≠ 0 := ne_of_gt (lt_trans hb hbz)
  have hrad : 0 < z ^ 2 - b ^ 2 := by nlinarith
  have hq : Real.sqrt (z ^ 2 - b ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrad)
  have hq2 := Real.sq_sqrt hrad.le
  have hratio := DiskCovering.Energy.SupportCapacity.profileRatio_alternative (j := 0) hb (by simpa using hbz)
  have heq : DiskCovering.Energy.SupportCapacity.profileSecond 0 b z = outerSecond b z := by
    rw [DiskCovering.Energy.SupportCapacity.profileSecond, hratio]
    simp only [DiskCovering.Energy.SupportCapacity.profileFirst, DiskCovering.Energy.SupportCapacity.profileRoot, sub_zero,
      outerSecond]
    field_simp [hz, hq, Real.pi_ne_zero]
    nlinarith [hq2]
  rw [← heq]
  exact h

theorem outerFirst_nonpos {b z : ℝ} (hb : 0 < b) (hbz : b < z) :
    outerFirst b z ≤ 0 := by
  have hz : 0 < z := lt_trans hb hbz
  unfold outerFirst
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

theorem outer_curvature {b z : ℝ} (hb : 0 < b) (hbz : b < z)
    (hpoly : 2 * z ^ 2 - b ^ 2 ≤ 2 * z * (z ^ 2 - b ^ 2)) :
    outerSecond b z ≤ -2 * outerFirst b z := by
  let q := Real.sqrt (z ^ 2 - b ^ 2)
  have hz : 0 < z := lt_trans hb hbz
  have hz0 := ne_of_gt hz
  have hrad : 0 < z ^ 2 - b ^ 2 := by nlinarith
  have hq0 : 0 < q := Real.sqrt_pos.mpr hrad
  have hq := ne_of_gt hq0
  have hq2 : q ^ 2 = z ^ 2 - b ^ 2 := Real.sq_sqrt hrad.le
  have hid : -2 * outerFirst b z - outerSecond b z =
      b / (Real.pi * z ^ 2 * q ^ 3) *
        (2 * z * (z ^ 2 - b ^ 2) - (2 * z ^ 2 - b ^ 2)) := by
    calc
      _ = b / (Real.pi * z ^ 2 * q ^ 3) *
          (2 * z * q ^ 2 - (2 * z ^ 2 - b ^ 2)) := by
        dsimp [outerFirst, outerSecond]
        change -2 * (-b / (Real.pi * z * q)) -
          b * (2 * z ^ 2 - b ^ 2) / (Real.pi * z ^ 2 * q ^ 3) = _
        field_simp [hz0, hq, Real.pi_ne_zero]
      _ = _ := by rw [hq2]
  have hn : 0 ≤ -2 * outerFirst b z - outerSecond b z := by
    rw [hid]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hpoly)
  linarith

theorem single_outer_curvature {z : ℝ} (hz : 3 / 2 ≤ z) :
    outerSecond 1 z ≤ -2 * outerFirst 1 z := by
  apply outer_curvature (by norm_num) (by linarith)
  have hf : 0 ≤ (z - 3 / 2) * (2 * z ^ 2 + z - 1 / 2) :=
    mul_nonneg (by linarith) (by nlinarith [sq_nonneg z])
  nlinarith

theorem repeated_outer_curvature {z : ℝ} (hz : 5 / 2 ≤ z) :
    outerSecond 2 z ≤ -2 * outerFirst 2 z := by
  apply outer_curvature (by norm_num) (by linarith)
  have hf : 0 ≤ (z - 5 / 2) * (2 * z ^ 2 + 3 * z - 1 / 2) :=
    mul_nonneg (by linarith) (by nlinarith [sq_nonneg z])
  nlinarith

def single (r a : ℝ) : ℝ := outer 1 (radial r a - 1)
def repeated (r a : ℝ) : ℝ := outer 2 (radial r a)
def singleFirst (r a : ℝ) : ℝ := outerFirst 1 (radial r a - 1) * radialFirst r a
def repeatedFirst (r a : ℝ) : ℝ := outerFirst 2 (radial r a) * radialFirst r a
def singleSecond (r a : ℝ) : ℝ :=
  outerSecond 1 (radial r a - 1) * radialFirst r a ^ 2 +
    outerFirst 1 (radial r a - 1) * radialSecond r a
def repeatedSecond (r a : ℝ) : ℝ :=
  outerSecond 2 (radial r a) * radialFirst r a ^ 2 +
    outerFirst 2 (radial r a) * radialSecond r a

/-- The broad-domain provider is an adapter to the existing mathematical
capacity definitions, not a replacement radius or a second capacity model. -/
theorem single_eq_basicCapacity (r a : ℝ) :
    single r a = DiskCovering.Energy.SupportCapacity.basicCapacity .F r a := by
  simp [single, outer, DiskCovering.Energy.SupportCapacity.basicCapacity, DiskCovering.Energy.SupportCapacity.profile,
    DiskCovering.Energy.SupportCapacity.BasicKind.shift, DiskCovering.Energy.SupportCapacity.BasicKind.span]

theorem repeated_eq_basicCapacity (r a : ℝ) :
    repeated r a = DiskCovering.Energy.SupportCapacity.basicCapacity .G r a := by
  simp [repeated, outer, DiskCovering.Energy.SupportCapacity.basicCapacity, DiskCovering.Energy.SupportCapacity.profile,
    DiskCovering.Energy.SupportCapacity.BasicKind.shift, DiskCovering.Energy.SupportCapacity.BasicKind.span]

theorem singleFirst_eq_basicFirst (r a : ℝ) :
    singleFirst r a = DiskCovering.Energy.SupportCapacity.basicFirst .F r a := by
  simp [singleFirst, outerFirst, DiskCovering.Energy.SupportCapacity.basicFirst, DiskCovering.Energy.SupportCapacity.profileFirst,
    DiskCovering.Energy.SupportCapacity.profileRoot, DiskCovering.Energy.SupportCapacity.BasicKind.shift, DiskCovering.Energy.SupportCapacity.BasicKind.span]

theorem repeatedFirst_eq_basicFirst (r a : ℝ) :
    repeatedFirst r a = DiskCovering.Energy.SupportCapacity.basicFirst .G r a := by
  simp [repeatedFirst, outerFirst, DiskCovering.Energy.SupportCapacity.basicFirst, DiskCovering.Energy.SupportCapacity.profileFirst,
    DiskCovering.Energy.SupportCapacity.profileRoot, DiskCovering.Energy.SupportCapacity.BasicKind.shift, DiskCovering.Energy.SupportCapacity.BasicKind.span]

theorem hasDerivAt_single {r a : ℝ} (hr : 0 < r) (hr' : r ≤ 2 / 7)
    (ha : a ∈ interior (Set.Icc (0 : ℝ) (Real.arcsin r / Real.pi))) :
    HasDerivAt (single r) (singleFirst r a) a := by
  obtain ⟨_, hc, hrad⟩ := interior_bounds hr hr' ha
  have ht := radial_lower hr hr' hc.le hrad.le
  exact (hasDerivAt_outer (b := 1) (by norm_num) (by linarith)).comp a
    ((hasDerivAt_radial (ne_of_gt hr) hrad).sub_const 1)

theorem hasDerivAt_repeated {r a : ℝ} (hr : 0 < r) (hr' : r ≤ 2 / 7)
    (ha : a ∈ interior (Set.Icc (0 : ℝ) (Real.arcsin r / Real.pi))) :
    HasDerivAt (repeated r) (repeatedFirst r a) a := by
  obtain ⟨_, hc, hrad⟩ := interior_bounds hr hr' ha
  have ht := radial_lower hr hr' hc.le hrad.le
  exact (hasDerivAt_outer (b := 2) (by norm_num) (by linarith)).comp a
    (hasDerivAt_radial (ne_of_gt hr) hrad)

theorem hasDerivAt_singleFirst {r a : ℝ} (hr : 0 < r) (hr' : r ≤ 2 / 7)
    (ha : a ∈ interior (Set.Icc (0 : ℝ) (Real.arcsin r / Real.pi))) :
    HasDerivAt (singleFirst r) (singleSecond r a) a := by
  obtain ⟨_, hc, hrad⟩ := interior_bounds hr hr' ha
  have ht := radial_lower hr hr' hc.le hrad.le
  have houter := (hasDerivAt_outerFirst (b := 1) (by norm_num) (by linarith)).comp a
    ((hasDerivAt_radial (ne_of_gt hr) hrad).sub_const 1)
  have hd := houter.mul (DiskCovering.Energy.SupportCapacity.RadialCalculus.hasDerivAt_radialFirst (ne_of_gt hr) hrad)
  convert hd using 1 <;> try rfl
  dsimp [singleSecond]
  ring

theorem hasDerivAt_repeatedFirst {r a : ℝ} (hr : 0 < r) (hr' : r ≤ 2 / 7)
    (ha : a ∈ interior (Set.Icc (0 : ℝ) (Real.arcsin r / Real.pi))) :
    HasDerivAt (repeatedFirst r) (repeatedSecond r a) a := by
  obtain ⟨_, hc, hrad⟩ := interior_bounds hr hr' ha
  have ht := radial_lower hr hr' hc.le hrad.le
  have houter := (hasDerivAt_outerFirst (b := 2) (by norm_num) (by linarith)).comp a
    (hasDerivAt_radial (ne_of_gt hr) hrad)
  have hd := houter.mul (DiskCovering.Energy.SupportCapacity.RadialCalculus.hasDerivAt_radialFirst (ne_of_gt hr) hrad)
  convert hd using 1 <;> try rfl
  dsimp [repeatedSecond]
  ring

private theorem composite_second_nonpos {f1 f2 t1 t2 : ℝ}
    (hf1 : f1 ≤ 0) (hf2 : f2 ≤ -2 * f1) (ht2 : 2 * t1 ^ 2 ≤ t2) :
    f2 * t1 ^ 2 + f1 * t2 ≤ 0 := by
  have h1 := mul_le_mul_of_nonneg_right hf2 (sq_nonneg t1)
  have h2 := mul_le_mul_of_nonpos_left ht2 hf1
  nlinarith

theorem singleSecond_nonpos {r a : ℝ} (hr : 0 < r) (hr' : r ≤ 2 / 7)
    (ha : a ∈ interior (Set.Icc (0 : ℝ) (Real.arcsin r / Real.pi))) :
    singleSecond r a ≤ 0 := by
  obtain ⟨_, hc, hrad⟩ := interior_bounds hr hr' ha
  have ht := radial_lower hr hr' hc.le hrad.le
  exact composite_second_nonpos
    (outerFirst_nonpos (b := 1) (by norm_num) (by linarith))
    (single_outer_curvature (by linarith))
    (radialSecond_gt_twice_square hr hr' ha).le

theorem repeatedSecond_nonpos {r a : ℝ} (hr : 0 < r) (hr' : r ≤ 2 / 7)
    (ha : a ∈ interior (Set.Icc (0 : ℝ) (Real.arcsin r / Real.pi))) :
    repeatedSecond r a ≤ 0 := by
  obtain ⟨_, hc, hrad⟩ := interior_bounds hr hr' ha
  have ht := radial_lower hr hr' hc.le hrad.le
  exact composite_second_nonpos
    (outerFirst_nonpos (b := 2) (by norm_num) (by linarith))
    (repeated_outer_curvature ht)
    (radialSecond_gt_twice_square hr hr' ha).le

theorem closed_radial_lower {r a : ℝ} (hr : 0 < r) (hr' : r ≤ 2 / 7)
    (ha : a ∈ Set.Icc (0 : ℝ) (Real.arcsin r / Real.pi)) :
    5 / 2 ≤ radial r a := by
  have h0 : 0 ≤ Real.pi * a := mul_nonneg Real.pi_pos.le ha.1
  have h1 : Real.pi * a ≤ Real.arcsin r := by
    have h := (le_div_iff₀ Real.pi_pos).mp ha.2
    linarith
  have hpi := Real.arcsin_le_pi_div_two r
  have hc : 0 ≤ Real.cos (Real.pi * a) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1.trans hpi⟩
  have hs0 : 0 ≤ Real.sin (Real.pi * a) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi / 2) ≤ Real.pi * a by linarith [Real.pi_pos]) hpi h1
  rw [Real.sin_arcsin (by linarith : -1 ≤ r) (by linarith : r ≤ 1)] at hs
  exact radial_lower hr hr' hc (by nlinarith)

theorem continuousOn_single {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2 / 7) :
    ContinuousOn (single r) (Set.Icc (0 : ℝ) (Real.arcsin r / Real.pi)) := by
  have hd : ContinuousOn (fun x => radial r x - 1)
      (Set.Icc (0 : ℝ) (Real.arcsin r / Real.pi)) :=
    (continuous_radial r).continuousOn.sub continuousOn_const
  have hinner : ContinuousOn (fun x => (1 : ℝ) / (radial r x - 1))
      (Set.Icc (0 : ℝ) (Real.arcsin r / Real.pi)) := by
    apply continuousOn_const.div hd
    intro x hx
    have h := closed_radial_lower hr hr' hx
    linarith
  exact (Real.continuous_arcsin.comp_continuousOn hinner).div_const Real.pi

theorem continuousOn_repeated {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2 / 7) :
    ContinuousOn (repeated r) (Set.Icc (0 : ℝ) (Real.arcsin r / Real.pi)) := by
  have hinner : ContinuousOn (fun x => (2 : ℝ) / radial r x)
      (Set.Icc (0 : ℝ) (Real.arcsin r / Real.pi)) := by
    apply continuousOn_const.div (continuous_radial r).continuousOn
    intro x hx
    have h := closed_radial_lower hr hr' hx
    linarith
  exact (Real.continuous_arcsin.comp_continuousOn hinner).div_const Real.pi

/-- Includes zero arcs and the singular square-root endpoint by continuity. -/
theorem single_concaveOn {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2 / 7) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) (Real.arcsin r / Real.pi)) (single r) := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (continuousOn_single hr hr')
    (fun a ha => (hasDerivAt_single hr hr' ha).hasDerivWithinAt)
    (fun a ha => (hasDerivAt_singleFirst hr hr' ha).hasDerivWithinAt)
  exact fun a ha => singleSecond_nonpos hr hr' ha

theorem repeated_concaveOn {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2 / 7) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) (Real.arcsin r / Real.pi)) (repeated r) := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (continuousOn_repeated hr hr')
    (fun a ha => (hasDerivAt_repeated hr hr' ha).hasDerivWithinAt)
    (fun a ha => (hasDerivAt_repeatedFirst hr hr' ha).hasDerivWithinAt)
  exact fun a ha => repeatedSecond_nonpos hr hr' ha


end

end DiskCovering.Energy.SupportCapacity.CapacityCalculus

module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic

@[expose] public section

/-! Continuous scalar envelopes used by the candidate Hessian.  In particular,
the separation-three envelope is proved concave on the full interval crossing
π/2; positivity at a list of angles is not used as a substitute for concavity. -/

namespace DiskCovering.N21.Lower.Candidate.CosineEnvelope

open Set
noncomputable section

/-- Continue a concave function by a supporting line at its right endpoint. -/
def extend (f : ℝ → ℝ) (b m x : ℝ) : ℝ :=
  if x ≤ b then f x else f b + m * (x - b)

private theorem extend_right (f : ℝ → ℝ) (b m x : ℝ) (h : b ≤ x) :
    extend f b m x = f b + m * (x - b) := by
  by_cases he : x = b
  · simp [extend, he]
  · have hbx : b < x := lt_of_le_of_ne h (Ne.symm he)
    simp [extend, not_le.mpr hbx]

private theorem extension_cross
    (f : ℝ → ℝ) (l b m x y a d : ℝ)
    (hf : ConcaveOn ℝ (Icc l b) f)
    (hsupport : ∀ t ∈ Icc l b, f t ≤ f b + m * (t - b))
    (hx : x ∈ Icc l b) (hy : b ≤ y)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (had : a + d = 1) :
    a * extend f b m x + d * extend f b m y ≤
      extend f b m (a * x + d * y) := by
  have hex : extend f b m x = f x := ite_eq_left hx.2
  have hey := extend_right f b m y hy
  rw [hex, hey]
  let z := a * x + d * y
  have hxy : x ≤ y := hx.2.trans hy
  have haeq : a = 1 - d := by linarith
  have haz : x ≤ z := by
    dsimp [z]
    rw [haeq]
    nlinarith [mul_nonneg hd (sub_nonneg.mpr hxy)]
  by_cases hzb : z ≤ b
  · rw [show a * x + d * y = z from rfl, extend, ite_eq_left hzb]
    by_cases hxb : x = b
    · have hze : z = b := by linarith
      have hprod : d * (y - b) = 0 := by
        dsimp [z] at hze
        rw [hxb, haeq] at hze
        nlinarith
      rw [hxb, hze]
      calc
        a * f b + d * (f b + m * (y - b)) =
            (a + d) * f b + m * (d * (y - b)) := by ring
        _ = f b := by rw [had, hprod]; ring
        _ ≤ f b := le_rfl
    · have hden : 0 < b - x := sub_pos.mpr (lt_of_le_of_ne hx.2 hxb)
      have hα : 0 ≤ (b - z) / (b - x) := div_nonneg (sub_nonneg.mpr hzb) hden.le
      have hβ : 0 ≤ (z - x) / (b - x) := div_nonneg (sub_nonneg.mpr haz) hden.le
      have hsum : (b - z) / (b - x) + (z - x) / (b - x) = 1 := by
        field_simp [ne_of_gt hden]; ring
      have harg : (b - z) / (b - x) * x + (z - x) / (b - x) * b = z := by
        field_simp [ne_of_gt hden]; ring
      have hconc := hf.2 hx (show b ∈ Icc l b from ⟨hx.1.trans hx.2, le_rfl⟩)
        hα hβ hsum
      simp only [smul_eq_mul] at hconc
      rw [harg] at hconc
      have hc := mul_le_mul_of_nonneg_left hconc hden.le
      have hcleared : (b - z) * f x + (z - x) * f b ≤ (b - x) * f z := by
        have heq : (b - x) * ((b - z) / (b - x) * f x + (z - x) / (b - x) * f b) =
            (b - z) * f x + (z - x) * f b := by
          field_simp [ne_of_gt hden]
        rw [heq] at hc
        exact hc
      have hp : 0 ≤ d * (y - b) * (f b - f x - m * (b - x)) :=
        mul_nonneg (mul_nonneg hd (sub_nonneg.mpr hy)) (by linarith [hsupport x hx])
      have hid : (b - x) * (f z - (a * f x + d * (f b + m * (y - b)))) =
          ((b - x) * f z - ((b - z) * f x + (z - x) * f b)) +
          d * (y - b) * (f b - f x - m * (b - x)) := by
        dsimp [z]
        rw [haeq]
        ring
      have hnonneg : 0 ≤ (b - x) * (f z - (a * f x + d * (f b + m * (y - b)))) := by
        rw [hid]
        linarith
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (by simpa [mul_comm] using hnonneg) hden)
  · rw [show a * x + d * y = z from rfl,
      extend_right f b m z (le_of_not_ge hzb)]
    have hp := mul_le_mul_of_nonneg_left (hsupport x hx) ha
    have hid : a * (f b + m * (x - b)) + d * (f b + m * (y - b)) =
        f b + m * (z - b) := by
      dsimp [z]
      rw [haeq]
      ring
    linarith

theorem extend_concave (f : ℝ → ℝ) (l b u m : ℝ)
    (_hlb : l ≤ b) (_hbu : b ≤ u)
    (hf : ConcaveOn ℝ (Icc l b) f)
    (hsupport : ∀ t ∈ Icc l b, f t ≤ f b + m * (t - b)) :
    ConcaveOn ℝ (Icc l u) (extend f b m) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a d ha hd had
  simp only [smul_eq_mul]
  by_cases hxb : x ≤ b
  · by_cases hyb : y ≤ b
    · have hz : a * x + d * y ≤ b := by
        have hx' := mul_le_mul_of_nonneg_left hxb ha
        have hy' := mul_le_mul_of_nonneg_left hyb hd
        calc
          a * x + d * y ≤ a * b + d * b := add_le_add hx' hy'
          _ = b := by rw [← add_mul, had]; ring
      simpa only [extend, ite_eq_left hxb, ite_eq_left hyb, ite_eq_left hz, smul_eq_mul] using
        hf.2 ⟨hx.1, hxb⟩ ⟨hy.1, hyb⟩ ha hd had
    · exact extension_cross f l b m x y a d hf hsupport ⟨hx.1, hxb⟩
        (le_of_not_ge hyb) ha hd had
  · by_cases hyb : y ≤ b
    · have hh := extension_cross f l b m y x d a hf hsupport ⟨hy.1, hyb⟩
        (le_of_not_ge hxb) hd ha (by linarith)
      simpa only [add_comm] using hh
    · have hx' : b ≤ x := le_of_not_ge hxb
      have hy' : b ≤ y := le_of_not_ge hyb
      have hz : b ≤ a * x + d * y := by
        have hx'' := mul_le_mul_of_nonneg_left hx' ha
        have hy'' := mul_le_mul_of_nonneg_left hy' hd
        calc
          b = a * b + d * b := by rw [← add_mul, had]; ring
          _ ≤ a * x + d * y := add_le_add hx'' hy''
      rw [extend_right f b m x hx', extend_right f b m y hy',
        extend_right f b m (a*x+d*y) hz]
      have haeq : a = 1-d := by linarith
      rw [haeq]
      apply le_of_eq
      ring

/-- Cosine is concave on the entire first quadrant. -/
theorem cos_concave : ConcaveOn ℝ (Icc 0 (Real.pi / 2)) Real.cos := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    Real.continuous_cos.continuousOn
    (fun x _ => (Real.hasDerivAt_cos x).hasDerivWithinAt)
    (fun x _ => (Real.hasDerivAt_sin x).neg.hasDerivWithinAt)
  intro x hx
  have hx' : x ∈ Icc 0 (Real.pi / 2) := interior_subset hx
  have hx0 : 0 ≤ x := hx'.1
  exact neg_nonpos.mpr (Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos], hx'.2⟩)

def clippedCos (x : ℝ) : ℝ :=
  if x ≤ Real.pi / 2 then Real.cos x else Real.pi / 2 - x

theorem cos_below_endpoint_tangent (x : ℝ) (_hx : 0 ≤ x) (hu : x ≤ Real.pi / 2) :
    Real.cos x ≤ Real.pi / 2 - x := by
  have h := (le_abs_self (Real.sin (Real.pi / 2 - x))).trans
    (Real.abs_sin_le_abs (x := Real.pi / 2 - x))
  have hnonneg : 0 ≤ Real.pi / 2 - x := sub_nonneg.mpr hu
  rw [abs_of_nonneg hnonneg] at h
  simpa [Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two] using h

theorem clippedCos_concave (u : ℝ) (hu : Real.pi / 2 ≤ u) :
    ConcaveOn ℝ (Icc 0 u) clippedCos := by
  have h := extend_concave Real.cos 0 (Real.pi / 2) u (-1)
    (by linarith [Real.pi_pos]) hu cos_concave
    (by intro x hx; simpa [Real.cos_pi_div_two] using cos_below_endpoint_tangent x hx.1 hx.2)
  have heq : extend Real.cos (Real.pi / 2) (-1) = clippedCos := by
    funext x
    by_cases hx : x ≤ Real.pi / 2 <;>
      simp [extend, clippedCos, hx, Real.cos_pi_div_two]
  rw [heq] at h
  exact h

theorem clippedCos_le_cos (x : ℝ) : clippedCos x ≤ Real.cos x := by
  by_cases hx : x ≤ Real.pi / 2
  · simp [clippedCos, hx]
  · have hnonneg : 0 ≤ x - Real.pi / 2 := by linarith
    have h := (le_abs_self (Real.sin (x - Real.pi / 2))).trans
      (Real.abs_sin_le_abs (x := x - Real.pi / 2))
    rw [abs_of_nonneg hnonneg] at h
    have hsin : Real.sin (x - Real.pi / 2) = -Real.cos x := by
      simp [Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]
    rw [hsin] at h
    simp only [clippedCos, ite_eq_right hx]
    linarith

theorem cos_nonpos_long (x : ℝ)
    (hl : Real.pi / 2 ≤ x) (hu : x ≤ 3 * Real.pi / 2) : Real.cos x ≤ 0 := by
  have hh : 0 ≤ Real.cos (x - Real.pi) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith, by linarith⟩
  simpa [Real.cos_sub, Real.cos_pi, Real.sin_pi] using hh

theorem cos_convex_long :
    ConvexOn ℝ (Icc (Real.pi / 2) (3 * Real.pi / 2)) Real.cos := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    Real.continuous_cos.continuousOn
    (fun x _ => (Real.hasDerivAt_cos x).hasDerivWithinAt)
    (fun x _ => (Real.hasDerivAt_sin x).neg.hasDerivWithinAt)
  intro x hx
  have hx' : x ∈ Icc (Real.pi / 2) (3 * Real.pi / 2) := interior_subset hx
  exact neg_nonneg.mpr (cos_nonpos_long x hx'.1 hx'.2)

def tangent (t x : ℝ) : ℝ := Real.cos t - Real.sin t * (x - t)

theorem tangent_le_cos_long (t x : ℝ)
    (ht : t ∈ Icc (Real.pi / 2) (3 * Real.pi / 2))
    (hx : x ∈ Icc (Real.pi / 2) (3 * Real.pi / 2)) : tangent t x ≤ Real.cos x := by
  rcases lt_trichotomy t x with htx | htx | hxt
  · have h := cos_convex_long.le_slope_of_hasDerivAt ht hx htx (Real.hasDerivAt_cos t)
    rw [slope_def_field] at h
    have hh := (le_div_iff₀ (sub_pos.mpr htx)).mp h
    dsimp [tangent]
    linarith
  · simp [tangent, htx]
  · have h := cos_convex_long.slope_le_of_hasDerivAt hx ht hxt (Real.hasDerivAt_cos t)
    rw [slope_def_field] at h
    have hh := (div_le_iff₀ (sub_pos.mpr hxt)).mp h
    dsimp [tangent]
    nlinarith

/-- Endpoint control on the short concave part extends the long-arc tangent
bound to the separation-four interval which starts just before π/2. -/
theorem tangent_le_cos_extended (lo t x : ℝ)
    (hl0 : 0 ≤ lo) (hlb : lo < Real.pi / 2)
    (ht : t ∈ Icc (Real.pi / 2) (3 * Real.pi / 2))
    (hleft : tangent t lo ≤ Real.cos lo)
    (hx : x ∈ Icc lo (3 * Real.pi / 2)) : tangent t x ≤ Real.cos x := by
  by_cases hxb : Real.pi / 2 ≤ x
  · exact tangent_le_cos_long t x ht ⟨hxb, hx.2⟩
  · let b := Real.pi / 2
    have hden : 0 < b - lo := sub_pos.mpr hlb
    have hu : x ≤ b := le_of_not_ge hxb
    have hα : 0 ≤ (b-x)/(b-lo) := div_nonneg (sub_nonneg.mpr hu) hden.le
    have hβ : 0 ≤ (x-lo)/(b-lo) := div_nonneg (sub_nonneg.mpr hx.1) hden.le
    have hsum : (b-x)/(b-lo)+(x-lo)/(b-lo)=1 := by field_simp [ne_of_gt hden]; ring
    have harg : (b-x)/(b-lo)*lo+(x-lo)/(b-lo)*b=x := by field_simp [ne_of_gt hden]; ring
    have hc := cos_concave.2 ⟨hl0, hlb.le⟩
      (show b ∈ Icc 0 (Real.pi/2) from ⟨by dsimp [b]; linarith [Real.pi_pos], le_rfl⟩)
      hα hβ hsum
    simp only [smul_eq_mul] at hc
    rw [harg] at hc
    have hright := tangent_le_cos_long t b ht
      ⟨le_rfl, by dsimp [b]; linarith [Real.pi_pos]⟩
    have hlow := add_le_add (mul_le_mul_of_nonneg_left hleft hα)
      (mul_le_mul_of_nonneg_left hright hβ)
    have heq : (b-x)/(b-lo)*tangent t lo+(x-lo)/(b-lo)*tangent t b = tangent t x := by
      dsimp [tangent]
      field_simp [ne_of_gt hden]; ring
    rw [heq] at hlow
    exact hlow.trans hc

end
end DiskCovering.N21.Lower.Candidate.CosineEnvelope

module

public import DiskCovering.Exact.Interval.IntervalHorner
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

/-!
A rational slope-error certificate for an actual concave function.

This provider does not assume a rational radius or a specific capacity
formula.  A consumer must prove concavity, the actual anchor value bound,
and the actual derivative enclosure.  The finite part checks all four
corners of the slope-error rectangle.  It then proves the affine bound on
the complete real interval, including both endpoints.
-/

namespace DiskCovering.Energy.Analytic.ConcaveSupportCertificate

structure Certificate where
  anchor : ℚ
  valueUpper : ℚ
  derivativeLower : ℚ
  derivativeUpper : ℚ
  price : ℚ
  intercept : ℚ
  errorUpper : ℚ
  deriving DecidableEq, Repr

def Facts (lower upper : ℚ) (c : Certificate) : Prop :=
  lower ≤ c.anchor ∧ c.anchor ≤ upper ∧
  c.derivativeLower ≤ c.derivativeUpper ∧
  (c.derivativeLower + c.price) * (lower - c.anchor) ≤ c.errorUpper ∧
  (c.derivativeLower + c.price) * (upper - c.anchor) ≤ c.errorUpper ∧
  (c.derivativeUpper + c.price) * (lower - c.anchor) ≤ c.errorUpper ∧
  (c.derivativeUpper + c.price) * (upper - c.anchor) ≤ c.errorUpper ∧
  c.valueUpper + c.price * c.anchor + c.errorUpper ≤ c.intercept

instance (lower upper : ℚ) (c : Certificate) : Decidable (Facts lower upper c) := by
  unfold Facts
  infer_instance

def check (lower upper : ℚ) (c : Certificate) : Bool := decide (Facts lower upper c)

theorem check_sound {lower upper : ℚ} {c : Certificate}
    (h : check lower upper c = true) : Facts lower upper c := of_decide_eq_true h

noncomputable section

/-- Only a derivative at the chosen anchor is needed; there is no endpoint
derivative assumption. -/
theorem le_tangent {f : ℝ → ℝ} {S : Set ℝ} {a x d : ℝ}
    (hconc : ConcaveOn ℝ S f) (ha : a ∈ S) (hx : x ∈ S)
    (hd : HasDerivAt f d a) : f x ≤ f a + d * (x - a) := by
  rcases lt_trichotomy a x with hax | hax | hxa
  · have hs := hconc.slope_le_of_hasDerivAt ha hx hax hd
    rw [slope_def_field] at hs
    have hm := (div_le_iff₀ (sub_pos.mpr hax)).mp hs
    linarith
  · subst x
    simp
  · have hs := hconc.le_slope_of_hasDerivAt hx ha hxa hd
    rw [slope_def_field] at hs
    have hm := (le_div_iff₀ (sub_pos.mpr hxa)).mp hs
    nlinarith

/-- The soundness conclusion is a continuous, full-domain inequality.
The certificate contains no real functions or geometric propositions. -/
theorem sound {lower upper : ℚ} {c : Certificate}
    (hc : check lower upper c = true) {f : ℝ → ℝ} {S : Set ℝ} {d x : ℝ}
    (hconc : ConcaveOn ℝ S f) (ha : (c.anchor : ℝ) ∈ S) (hx : x ∈ S)
    (hbox : (lower : ℝ) ≤ x ∧ x ≤ (upper : ℝ))
    (hvalue : f c.anchor ≤ (c.valueUpper : ℝ))
    (hderiv : HasDerivAt f d c.anchor)
    (hd : (c.derivativeLower : ℝ) ≤ d ∧ d ≤ (c.derivativeUpper : ℝ)) :
    f x ≤ (c.intercept : ℝ) - (c.price : ℝ) * x := by
  obtain ⟨_, _, _, hll, hlu, hul, huu, hcst⟩ := check_sound hc
  have hrect : (d + (c.price : ℝ)) * (x - (c.anchor : ℝ)) ≤
      (c.errorUpper : ℝ) := by
    apply Exact.Interval.IntervalHorner.rectangle_upper
      (show (c.derivativeLower : ℝ) + c.price ≤ d + c.price ∧
        d + c.price ≤ (c.derivativeUpper : ℝ) + c.price from
        ⟨by linarith [hd.1], by linarith [hd.2]⟩)
      (show (lower : ℝ) - c.anchor ≤ x - c.anchor ∧
        x - c.anchor ≤ (upper : ℝ) - c.anchor from
        ⟨by linarith [hbox.1], by linarith [hbox.2]⟩)
    exact ⟨by exact_mod_cast hll, by exact_mod_cast hlu,
      by exact_mod_cast hul, by exact_mod_cast huu⟩
  have hconst : (c.valueUpper : ℝ) + (c.price : ℝ) * c.anchor + c.errorUpper ≤
      (c.intercept : ℝ) := by exact_mod_cast hcst
  have ht := le_tangent hconc ha hx hderiv
  nlinarith


end
end DiskCovering.Energy.Analytic.ConcaveSupportCertificate

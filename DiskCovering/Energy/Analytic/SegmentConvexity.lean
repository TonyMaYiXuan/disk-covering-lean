module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Tactic

@[expose] public section

/-!
One-dimensional transport of a second-derivative certificate along a closed
segment.  The first derivative is supplied explicitly, so the consumer need
not rewrite a multivariate Hessian through the total `deriv` operator.
Continuity and endpoint behavior follow from the stated actual derivatives.
-/

namespace DiskCovering.Energy.Analytic.SegmentConvexity

open Set
noncomputable section

/-- A nonnegative second derivative on the whole parameter interval yields
convexity, including both endpoints. -/
theorem convex_on_unit_interval {f f' f'' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f' (f'' t) t)
    (hsecond : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f'' t) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) f := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (f' := f') (f'' := f'') (convex_Icc 0 1)
  · intro t ht
    exact (hf t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hf t (interior_subset ht)).hasDerivWithinAt
  · intro t ht
    exact (hf' t (interior_subset ht)).hasDerivWithinAt
  · intro t ht
    exact hsecond t (interior_subset ht)

/-- The tangent at the candidate endpoint supports the value at the target
endpoint.  This form also permits a nonzero first-order term. -/
theorem tangent_le_endpoint {f f' f'' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f' (f'' t) t)
    (hsecond : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f'' t) :
    f 0 + f' 0 ≤ f 1 := by
  have hc := convex_on_unit_interval hf hf' hsecond
  have hs := hc.le_slope_of_hasDerivAt
    (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
    (show (0 : ℝ) < 1 by norm_num)
    (hf 0 (by norm_num))
  simp only [slope, sub_zero, inv_one, one_smul] at hs
  change f' 0 ≤ f 1 - f 0 at hs
  linarith

/-- A stationary zero at the candidate endpoint is a global lower bound
throughout this segment, in particular at its target endpoint. -/
theorem endpoint_nonneg {f f' f'' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f' (f'' t) t)
    (hsecond : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f'' t)
    (hzero : f 0 = 0) (hstationary : f' 0 = 0) : 0 ≤ f 1 := by
  have h := tangent_le_endpoint hf hf' hsecond
  simpa only [hzero, hstationary, zero_add] using h

/-- Reinsert a nonnegative product correction after proving convexity of
the corrected function.  The endpoint identity binds the certificate to
the actual uncorrected value `F`; all three sign hypotheses are explicit. -/
theorem corrected_endpoint_lower_bound {q q' q'' : ℝ → ℝ}
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt q (q' t) t)
    (hq' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt q' (q'' t) t)
    (hsecond : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ q'' t)
    (hzero : q 0 = 0) (hstationary : q' 0 = 0)
    {F κ d0 d4 : ℝ} (hendpoint : q 1 = F - κ*d0*d4)
    (hκ : 0 ≤ κ) (hd0 : 0 ≤ d0) (hd4 : 0 ≤ d4) :
    κ*d0*d4 ≤ F ∧ 0 ≤ F := by
  have hq1 := endpoint_nonneg hq hq' hsecond hzero hstationary
  rw [hendpoint] at hq1
  have hp := mul_nonneg (mul_nonneg hκ hd0) hd4
  constructor <;> linarith

end
end DiskCovering.Energy.Analytic.SegmentConvexity

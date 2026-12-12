module

public import DiskCovering.Energy.Harmonic.HarmonicFlow
public import DiskCovering.Energy.Harmonic.TargetVarianceDifferential
public import DiskCovering.Energy.Harmonic.HarmonicFourierDifferential

@[expose] public section

/-! The 99 rods use different penalties. All finite sums below retain the
same edge, weight, test point and actual point. In particular this does not
replace the 99 numbers by a common coefficient, which is insufficient for
this candidate. -/
namespace DiskCovering.N23.Lower.Candidate.VariablePenalty
open Energy.Harmonic (harmonic_flow_upper targetVarianceGap targetVarianceGap_deriv_of_contacts target_variance_term weightedRodLength weightedRodLength_nonneg)
open Energy.Graph (divergence weightedEnergy weightedForce)
open Geometry.Basic (dot length length_nonneg length_sq sqNorm vsub)
open scoped BigOperators
noncomputable section

variable {E V : Type*} [Fintype E]

def gap (edges : E → V × V) (w : E → ℝ) (a : V → Point)
    (r : ℝ) (c : E → ℝ) : ℝ :=
  weightedEnergy edges w a - r^2 +
    ∑ e, w e * (c e / r^2) *
      (sqDist (a (edges e).1) (a (edges e).2) - r^2)^2

theorem zero_of_contacts (edges : E → V × V) (w : E → ℝ)
    (a : V → Point) (r : ℝ) (c : E → ℝ)
    (hsum : ∑ e, w e = 1)
    (hcontact : ∀ e, sqDist (a (edges e).1) (a (edges e).2) = r^2) :
    gap edges w a r c = 0 := by
  simp [gap, weightedEnergy, hcontact, ← Finset.sum_mul, hsum]

/-- Equation (3.2) of the 99-rod argument, in inequality form. Each rod
uses its own coefficient and its own full-domain length bound. -/
theorem flow_gap (edges : E → V × V) (w : E → ℝ) (a : V → Point)
    {r : ℝ} (c : E → ℝ) (hr : 0 < r) (hw : ∀ e, 0 ≤ w e)
    (hsum : ∑ e, w e = 1)
    (hc : ∀ e, c e * (length (vsub (a (edges e).1) (a (edges e).2))+r)^2 ≤ r^2) :
    gap edges w a r c ≤
      2*(weightedEnergy edges w a-r*weightedRodLength edges w a) := by
  have hs (e : E) : length (vsub (a (edges e).1) (a (edges e).2))^2 =
      sqDist (a (edges e).1) (a (edges e).2) := by
    simpa [sqNorm, vsub, sqDist] using
      length_sq (vsub (a (edges e).1) (a (edges e).2))
  have ht (e : E) := target_variance_term hr (hc e)
  simp_rw [hs] at ht
  have hb := Finset.sum_le_sum (s := Finset.univ)
    (fun e _ => mul_le_mul_of_nonneg_left (ht e) (hw e))
  have hleft :
      (∑ e, w e * (c e/r^2 *
        (sqDist (a (edges e).1) (a (edges e).2)-r^2)^2)) =
      ∑ e, w e * (c e/r^2) *
        (sqDist (a (edges e).1) (a (edges e).2)-r^2)^2 := by
    apply Finset.sum_congr rfl
    intro e _
    ring
  have hright :
      (∑ e, w e * (sqDist (a (edges e).1) (a (edges e).2)+r^2-
        2*r*length (vsub (a (edges e).1) (a (edges e).2)))) =
      weightedEnergy edges w a+r^2-2*r*weightedRodLength edges w a := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hsum, one_mul]
    congr 1
    rw [weightedRodLength, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [hleft, hright] at hb
  unfold gap
  linarith

/-- The nonnegative penalty potential itself excludes zero test-flow length.
This removes an otherwise unnecessary connectivity/strict-anchor premise. -/
theorem weighted_length_positive (edges : E → V × V) (w : E → ℝ)
    (a : V → Point) {r cmax : ℝ} (c : E → ℝ)
    (hr : 0 < r) (hcmax : cmax < 1) (hc : ∀ e, c e ≤ cmax)
    (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e, w e = 1)
    (hgap : 0 ≤ gap edges w a r c) :
    0 < weightedRodLength edges w a := by
  classical
  have hnonneg := weightedRodLength_nonneg edges w a hw
  by_contra hn
  have hz : weightedRodLength edges w a = 0 :=
    le_antisymm (le_of_not_gt hn) hnonneg
  have hterms : ∀ e, w e * length (vsub (a (edges e).1) (a (edges e).2)) = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun e (_ : e ∈ Finset.univ) => mul_nonneg (hw e) (length_nonneg _))).mp hz
    exact fun e => h e (Finset.mem_univ _)
  have hs (e : E) : length (vsub (a (edges e).1) (a (edges e).2))^2 =
      sqDist (a (edges e).1) (a (edges e).2) := by
    simpa [sqNorm, vsub, sqDist] using
      length_sq (vsub (a (edges e).1) (a (edges e).2))
  have he (e : E) : w e * sqDist (a (edges e).1) (a (edges e).2) = 0 := by
    rw [← hs e, pow_two, ← mul_assoc, hterms e, zero_mul]
  have hv (e : E) :
      w e * (c e/r^2) * (sqDist (a (edges e).1) (a (edges e).2)-r^2)^2 =
        r^2 * (w e*c e) := by
    rcases mul_eq_zero.mp (hterms e) with hw0 | hx0
    · simp [hw0]
    · rw [← hs e, hx0]
      field_simp [hr.ne']
      ring
  have henergy : weightedEnergy edges w a = 0 := by simp [weightedEnergy, he]
  have hmean : (∑ e, w e*c e) ≤ cmax := by
    calc
      _ ≤ ∑ e, w e*cmax :=
        Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hc e) (hw e))
      _ = cmax := by rw [← Finset.sum_mul, hsum, one_mul]
  have hformula : gap edges w a r c = r^2 * ((∑ e, w e*c e)-1) := by
    simp only [gap, henergy, hv, ← Finset.mul_sum]
    ring
  rw [hformula] at hgap
  have hnegative := mul_neg_of_pos_of_neg (sq_pos_of_pos hr)
    (sub_neg.mpr (hmean.trans_lt hcmax))
  exact (not_lt_of_ge hgap) hnegative

/-- Complete continuous lower-bound semantics for individual rod penalties.
The remaining potential and length inequalities are on the entire same
physical angle domain; no local-neighbourhood assumption is introduced. -/
theorem lower_bound [Fintype V] [DecidableEq V]
    (edges : E → V × V) (w : E → ℝ) (a z : V → Point) (anchors : Finset V)
    {r ρ cmax : ℝ} (c : E → ℝ) (hr : 0 < r)
    (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e, w e = 1)
    (hanchors : ∀ v ∈ anchors, a v = z v)
    (hfree : ∀ v ∉ anchors, divergence (fun e => (edges e).1)
      (fun e => (edges e).2) (weightedForce edges w a) v = (0,0))
    (hcmax : cmax < 1) (hcmean : ∀ e, c e ≤ cmax)
    (hc : ∀ e, c e*(length (vsub (a (edges e).1) (a (edges e).2))+r)^2 ≤ r^2)
    (hgap : 0 ≤ gap edges w a r c)
    (hrods : ∀ e, length (vsub (z (edges e).1) (z (edges e).2)) ≤ ρ) : r ≤ ρ := by
  have hu := harmonic_flow_upper edges w a z anchors hw hanchors hfree hrods
  have hg := flow_gap edges w a c hr hw hsum hc
  have hp := weighted_length_positive edges w a c hr hcmax hcmean hw hsum hgap
  nlinarith

/-- Differentiation at exact contacts for the individual-penalty function.
All 99 correction terms have zero derivative separately. -/
theorem deriv_of_contacts [Fintype V] [DecidableEq V]
    (edges : E → V × V) (w : E → ℝ)
    (z : ℝ → V → Point) (velocity : V → Point) (s₀ r : ℝ) (c : E → ℝ)
    (hx : ∀ v, HasDerivAt (fun s => (z s v).1) (velocity v).1 s₀)
    (hy : ∀ v, HasDerivAt (fun s => (z s v).2) (velocity v).2 s₀)
    (hcontact : ∀ e, sqDist (z s₀ (edges e).1) (z s₀ (edges e).2) = r^2) :
    HasDerivAt (fun s => gap edges w (z s) r c)
      (2 * ∑ v, dot
        (divergence (fun e => (edges e).1) (fun e => (edges e).2)
          (weightedForce edges w (z s₀)) v) (velocity v)) s₀ := by
  let X : E → ℝ → ℝ := fun e s =>
    sqDist (z s (edges e).1) (z s (edges e).2)
  have hX (e : E) : HasDerivAt (X e)
      (2 * dot (vsub (z s₀ (edges e).1) (z s₀ (edges e).2))
        (vsub (velocity (edges e).1) (velocity (edges e).2))) s₀ := by
    have hdx := (hx (edges e).1).sub (hx (edges e).2)
    have hdy := (hy (edges e).1).sub (hy (edges e).2)
    have h := (hdx.pow 2).add (hdy.pow 2)
    convert h using 1
    all_goals first | rfl | (simp [vsub, dot]; ring)
  have hvariance : HasDerivAt
      (fun s => ∑ e, w e*(c e/r^2)*(X e s-r^2)^2) 0 s₀ := by
    have hterm (e : E) : HasDerivAt
        (fun s => w e*(c e/r^2)*(X e s-r^2)^2) 0 s₀ := by
      have h := (((hX e).sub_const (r^2)).pow 2).const_mul (w e*(c e/r^2))
      convert h using 1
      simp [hcontact e, X]
    convert HasDerivAt.fun_sum (fun e (_ : e ∈ (Finset.univ : Finset E)) => hterm e) using 1
    simp
  have he := targetVarianceGap_deriv_of_contacts edges w z velocity s₀ r 0 hx hy hcontact
  have hfun : (fun s => gap edges w (z s) r c) =
      (fun s => targetVarianceGap edges w (z s) r 0) +
        (fun s => ∑ e, w e * (c e / r^2) * (X e s - r^2)^2) := by
    funext s
    simp [Pi.add_apply, gap, targetVarianceGap, X]
  rw [hfun]
  simpa only [add_zero] using he.add hvariance

theorem deriv_of_contacts_zero [Fintype V] [DecidableEq V]
    (edges : E → V × V) (w : E → ℝ)
    (z : ℝ → V → Point) (velocity : V → Point) (s₀ r : ℝ) (c : E → ℝ)
    (hx : ∀ v, HasDerivAt (fun s => (z s v).1) (velocity v).1 s₀)
    (hy : ∀ v, HasDerivAt (fun s => (z s v).2) (velocity v).2 s₀)
    (hcontact : ∀ e, sqDist (z s₀ (edges e).1) (z s₀ (edges e).2) = r^2)
    (hwork : ∀ v, dot
      (divergence (fun e => (edges e).1) (fun e => (edges e).2)
        (weightedForce edges w (z s₀)) v) (velocity v) = 0) :
    HasDerivAt (fun s => gap edges w (z s) r c) 0 s₀ := by
  have h := deriv_of_contacts edges w z velocity s₀ r c hx hy hcontact
  convert h using 1
  simp [hwork]

end
end DiskCovering.N23.Lower.Candidate.VariablePenalty

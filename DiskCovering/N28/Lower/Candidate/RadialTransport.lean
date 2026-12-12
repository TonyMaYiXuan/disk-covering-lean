module

public import DiskCovering.N28.Lower.Candidate.Network
public import DiskCovering.N28.Root.ComparisonRadius

@[expose] public section

/-! Continuous consumers for the N28 variance and radial-transport estimates.
The competitor and its harmonic extension have the same 16 anchors. The
bounds on the variance, response, and path energy are explicit mathematical
inputs here. -/
namespace DiskCovering.N28.Lower.Candidate
open Root (upperRadius upperRadiusQ)
open Energy.Analytic (weightedRodLength_pos_of_variance_gap)
open Energy.Harmonic (harmonic_variance_lower_bound targetVarianceGap)
open Energy.Graph (divergence weightedForce)
open Geometry.Basic (length length_nonneg vsub)
open scoped BigOperators

/-- The exact scalar enclosure (6) in the 113-rod variance proof suffices to
make every term of the variance-flow remainder nonnegative. -/
theorem rod_penalty {x r : ℝ} (hr : 0 < r) (hx : 0 ≤ x)
    (hbudget : x^2 ≤ (239/100 : ℝ)*r^2) : (2/25 : ℝ)*(x+r)^2 ≤ r^2 := by
  have hxr : x ≤ (8/5 : ℝ)*r := by
    by_contra! h
    have ht := mul_self_lt_mul_self (by positivity : 0 ≤ (8/5 : ℝ)*r) h
    nlinarith only [ht, hbudget, sq_nonneg r]
  have hs := mul_self_le_mul_self (by linarith : 0 ≤ x+r) (by linarith : x+r ≤ (13/5)*r)
  nlinarith [sq_nonneg r]

theorem realized_radius_le (w : Fin 113 → ℝ) (a z : Fin 71 → Point) {r ρ : ℝ}
    (hr : 0 < r) (hw : ∀ e, 0 < w e) (hsum : ∑ e, w e = 1)
    (ha : ∀ v ∈ boundaryNodes, a v = z v)
    (hfree : ∀ v ∉ boundaryNodes, divergence (fun e => (rods e).1)
      (fun e => (rods e).2) (weightedForce rods w a) v = (0,0))
    (hbudget : ∀ e, (length (vsub (a (rods e).1) (a (rods e).2)))^2 ≤ (239/100 : ℝ)*r^2)
    (hvariance : 0 ≤ targetVarianceGap rods w a r (2/25))
    (hrods : ∀ e, length (vsub (z (rods e).1) (z (rods e).2)) ≤ ρ) : r ≤ ρ :=
  harmonic_variance_lower_bound rods w a z boundaryNodes hr (fun e => (hw e).le) hsum ha hfree
    (fun e => rod_penalty hr (length_nonneg _) (hbudget e)) hvariance
    (weightedRodLength_pos_of_variance_gap rods w a hr (by norm_num) hw hsum hvariance) hrods

noncomputable def radiusFloor : ℝ := 22572499119034 / 100000000000000

/-- The Hessian lower bound integrated along the anchor segment pays for the
angular displacement through the harmonic work estimate and Jensen's bound. -/
theorem angular_displacement {r u S M P d : ℝ}
    (hr : r ≤ u) (hS : 0 < S) (hwork : M ≤ u*S) (hjensen : S^2 ≤ M)
    (hgap : P ≤ 2*(M-r*S)) (hcurve : d/400000 ≤ P) :
    d ≤ 800000*u*(u-r) := by
  have hs : S ≤ u := by
    by_contra! ht
    nlinarith only [mul_pos hS (sub_pos.mpr ht), hjensen, hwork]
  have hm := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hr)
  linarith only [hcurve, hgap, hwork, hm]

theorem numerical_transport {r d e : ℝ}
    (hrlo : radiusFloor ≤ r) (hrhi : r ≤ upperRadius)
    (hd : d ≤ 800000*upperRadius*(upperRadius-r))
    (he : e ≤ upperRadius^2-r^2+r^2*d) :
    Real.sqrt d < 1/400 ∧ Real.sqrt (400*e) < 11/1000 := by
  have hlow : 0 ≤ radiusFloor := by norm_num [radiusFloor]
  have hu : 0 ≤ upperRadius := by norm_num [upperRadius, upperRadiusQ]
  let cap := 800000*upperRadius*(upperRadius-radiusFloor)
  have hcap : 0 ≤ cap := by norm_num [cap, upperRadius, upperRadiusQ, radiusFloor]
  have hd' : d ≤ cap := hd.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left hrlo _) (by positivity))
  have hslo := mul_self_le_mul_self hlow hrlo
  have hshi := mul_self_le_mul_self (hlow.trans hrlo) hrhi
  have hm₁ := mul_le_mul_of_nonneg_left hd' (sq_nonneg r)
  have hm₂ := mul_le_mul_of_nonneg_right hshi hcap
  have he' : e ≤ upperRadius^2-radiusFloor^2+upperRadius^2*cap := by
    nlinarith only [he, hm₁, hm₂, hslo]
  constructor
  · apply (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1/400)).2
    exact hd'.trans_lt (by norm_num [cap, upperRadius, upperRadiusQ, radiusFloor])
  · apply (Real.sqrt_lt' (by norm_num : (0:ℝ) < 11/1000)).2
    calc
      400*e ≤ 400*(upperRadius^2-radiusFloor^2+upperRadius^2*cap) :=
        mul_le_mul_of_nonneg_left he' (by norm_num)
      _ < _ := by norm_num [cap, upperRadius, upperRadiusQ, radiusFloor]

end DiskCovering.N28.Lower.Candidate

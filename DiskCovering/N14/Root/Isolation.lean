module

public import DiskCovering.N14.Root.Definition
public import DiskCovering.N14.Root.IsolationData
public import Mathlib.Topology.Order.IntermediateValue
meta import DiskCovering.N14.Root.Definition
meta import DiskCovering.N14.Root.IsolationData

@[expose] public section
/-! The original seventeen-degree radius polynomial has exactly one zero in
its original open 10^-60 interval. All numerical claims use finite rational
or integer arithmetic; IVT and monotonicity are proved over the reals. -/
namespace DiskCovering.N14.Root.Isolation

open IsolationData

private def evalRat : List ℤ → ℚ → ℚ
  | [], _ => 0
  | a :: cs, x => (a : ℚ) + x * evalRat cs x

private theorem evalRat_cast (cs : List ℤ) (x : ℚ) :
    (evalRat cs x : ℝ) = Exact.Interval.IntervalHorner.eval cs (x : ℝ) := by
  induction cs with
  | nil => simp [evalRat, Exact.Interval.IntervalHorner.eval]
  | cons a cs ih =>
    simp only [evalRat, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast,
      Exact.Interval.IntervalHorner.eval, ih]

private theorem evaluate_map_int (cs : List ℤ) (x : ℝ) :
    evaluate (cs.map (fun c : ℤ => (c : ℚ))) x =
      Exact.Interval.IntervalHorner.eval cs x := by
  induction cs with
  | nil => simp [evaluate, Exact.Interval.IntervalHorner.eval]
  | cons a cs ih =>
    simpa [evaluate, Exact.Interval.IntervalHorner.eval] using congrArg (fun t : ℝ => (a : ℝ) + x*t) ih

private theorem coefficient_binding :
    Input.radiusPolynomial = coefficients.map (fun c : ℤ => (c : ℚ)) := by
  decide +kernel

theorem evaluate_binding (x : ℝ) :
    evaluate Input.radiusPolynomial x = Exact.Interval.IntervalHorner.eval coefficients x := by
  rw [coefficient_binding]
  exact evaluate_map_int coefficients x

structure Certificate where
  bounds : Exact.Interval.IntervalHorner.Bounds
  rest : List Exact.Interval.IntervalHorner.Bounds
  deriving Repr

/-- The trace is tied to the original P and both original endpoints. -/
@[no_expose] def check (c : Certificate) : Bool :=
  decide (0 < denominator ∧
    (lowerNumerator : ℚ) = (denominator : ℚ) * Input.radiusLo ∧
    (upperNumerator : ℚ) = (denominator : ℚ) * Input.radiusHi ∧
    Input.radiusLo < Input.radiusHi ∧
    0 < evalRat coefficients Input.radiusLo ∧
    evalRat coefficients Input.radiusHi < 0 ∧ c.bounds.upper < 0) &&
  Exact.Interval.IntervalHorner.check denominator lowerNumerator upperNumerator
    (Exact.Interval.IntervalHorner.derivativeCoeffs coefficients) c.bounds c.rest

def actual : Certificate := ⟨derivativeBounds, derivativeRest⟩

/-- Exact rational endpoints have over one thousand decimal digits after
Horner evaluation; use the project's audited native finite evaluator. -/
theorem actual_check : check actual = true := by native_decide

theorem sound (c : Certificate) (hc : check c = true) : RootGoal := by
  have h : (0 < denominator ∧
      (lowerNumerator : ℚ) = (denominator : ℚ) * Input.radiusLo ∧
      (upperNumerator : ℚ) = (denominator : ℚ) * Input.radiusHi ∧
      Input.radiusLo < Input.radiusHi ∧
      0 < evalRat coefficients Input.radiusLo ∧
      evalRat coefficients Input.radiusHi < 0 ∧ c.bounds.upper < 0) ∧
      Exact.Interval.IntervalHorner.check denominator lowerNumerator upperNumerator
        (Exact.Interval.IntervalHorner.derivativeCoeffs coefficients) c.bounds c.rest = true := by
    simpa only [check, Bool.and_eq_true, decide_eq_true_eq] using hc
  obtain ⟨⟨hD, hL, hU, hLU, hPL, hPU, hnegative⟩, htrace⟩ := h
  have hDR : (0 : ℝ) < denominator := by exact_mod_cast hD
  have hLR : (lowerNumerator : ℝ) = (denominator : ℝ) * (Input.radiusLo : ℝ) := by
    exact_mod_cast hL
  have hUR : (upperNumerator : ℝ) = (denominator : ℝ) * (Input.radiusHi : ℝ) := by
    exact_mod_cast hU
  have hLUR : (Input.radiusLo : ℝ) < (Input.radiusHi : ℝ) := by
    exact_mod_cast hLU
  have hPLR : 0 < Exact.Interval.IntervalHorner.eval coefficients (Input.radiusLo : ℝ) := by
    rw [← evalRat_cast]
    exact_mod_cast hPL
  have hPUR : Exact.Interval.IntervalHorner.eval coefficients (Input.radiusHi : ℝ) < 0 := by
    rw [← evalRat_cast]
    exact_mod_cast hPU
  have hderivative (x : ℝ)
      (hx : x ∈ Set.Icc (Input.radiusLo : ℝ) (Input.radiusHi : ℝ)) :
      Exact.Interval.IntervalHorner.eval (Exact.Interval.IntervalHorner.derivativeCoeffs coefficients) x < 0 := by
    have hx' : (lowerNumerator : ℝ) ≤ (denominator : ℝ)*x ∧
        (denominator : ℝ)*x ≤ (upperNumerator : ℝ) := by
      rw [hLR, hUR]
      exact ⟨mul_le_mul_of_nonneg_left hx.1 hDR.le,
        mul_le_mul_of_nonneg_left hx.2 hDR.le⟩
    have hb := Exact.Interval.IntervalHorner.check_sound hD _ c.bounds c.rest htrace hx'
    have hn : (c.bounds.upper : ℝ) < 0 := by exact_mod_cast hnegative
    have hm : (denominator : ℝ) *
        Exact.Interval.IntervalHorner.eval (Exact.Interval.IntervalHorner.derivativeCoeffs coefficients) x < 0 :=
      hb.2.trans_lt hn
    by_contra! hnonneg
    have hprod := mul_nonneg hDR.le hnonneg
    linarith
  have hmono : StrictAntiOn (Exact.Interval.IntervalHorner.eval coefficients)
      (Set.Icc (Input.radiusLo : ℝ) (Input.radiusHi : ℝ)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (Exact.Interval.IntervalHorner.continuous_eval _).continuousOn
    intro x hx
    rw [(Exact.Interval.IntervalHorner.hasDerivAt_eval coefficients x).deriv]
    exact hderivative x (interior_subset hx)
  obtain ⟨r, hrI, hrZero⟩ :=
    intermediate_value_Icc' hLUR.le (Exact.Interval.IntervalHorner.continuous_eval coefficients).continuousOn
      (show (0 : ℝ) ∈ Set.Icc
        (Exact.Interval.IntervalHorner.eval coefficients (Input.radiusHi : ℝ))
        (Exact.Interval.IntervalHorner.eval coefficients (Input.radiusLo : ℝ)) from ⟨hPUR.le, hPLR.le⟩)
  have hrL : (Input.radiusLo : ℝ) < r := by
    by_contra! hle
    have he : r = (Input.radiusLo : ℝ) := le_antisymm hle hrI.1
    rw [he] at hrZero
    linarith
  have hrU : r < (Input.radiusHi : ℝ) := by
    by_contra! hle
    have he : r = (Input.radiusHi : ℝ) := le_antisymm hrI.2 hle
    rw [he] at hrZero
    linarith
  refine ⟨r, ⟨hrL, hrU, ?_⟩, ?_⟩
  · rw [evaluate_binding]
    exact hrZero
  · intro s hs
    apply hmono.injOn ⟨hs.1.le, hs.2.1.le⟩ hrI
    have hsZero := hs.2.2
    rw [evaluate_binding] at hsZero
    exact hsZero.trans hrZero.symm

end DiskCovering.N14.Root.Isolation

namespace DiskCovering.N14.Root

/-- Unconditional existence and uniqueness for the public root definition. -/
theorem rootGoal : RootGoal := Isolation.sound Isolation.actual Isolation.actual_check

theorem radius_isRadius : IsRadius Root.radius := exactRoot_spec rootGoal

theorem radius_pos : 0 < Root.radius := by
  have hl : (0 : ℝ) < Input.radiusLo := by norm_num [Input.radiusLo]
  exact hl.trans radius_isRadius.1

theorem radius_lt_one_third : Root.radius < (1 : ℝ)/3 := by
  have hu : (Input.radiusHi : ℝ) < (1 : ℝ)/3 := by norm_num [Input.radiusHi]
  exact radius_isRadius.2.1.trans hu

/-- Existence and uniqueness of the optimal covering radius. -/
public theorem root_exists_unique : ∃! r : ℝ, IsRadius r := rootGoal

end DiskCovering.N14.Root

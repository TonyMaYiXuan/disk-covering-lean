module

public import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.Energy.Analytic.RadianCosineEnvelope
public import Mathlib.Tactic

@[expose] public section

/-! Exact whole-interval curvature for turn coordinates. The minimum of
cos(2πt) on [lo,hi] is at the appropriate endpoint, unless the interval
crosses one half-turn, in which case -1 is used. Checking a few sampled
interior points is never substituted for this theorem. -/
namespace DiskCovering.Energy.Analytic.CosineCurvature

noncomputable section

theorem turn_antitone {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    Real.cos (2*Real.pi*b) ≤ Real.cos (2*Real.pi*a) := by
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · positivity
  · nlinarith [Real.pi_pos]
  · exact mul_le_mul_of_nonneg_left hab (by positivity)

theorem turn_reflect (a : ℝ) : Real.cos (2*Real.pi*(1-a)) = Real.cos (2*Real.pi*a) := by
  have he : 2*Real.pi*(1-a) = 2*Real.pi - 2*Real.pi*a := by ring
  rw [he, Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]
  ring

theorem turn_monotone {a b : ℝ} (ha : 1/2 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Real.cos (2*Real.pi*a) ≤ Real.cos (2*Real.pi*b) := by
  have h := turn_antitone (a := 1-b) (b := 1-a)
    (by linarith) (by linarith) (by linarith)
  simpa only [turn_reflect] using h

end

def check (lo hi lower : ℚ) : Bool :=
  decide (0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 1) &&
    (if hi ≤ 1/2 then Exact.Interval.RationalTrig.checkCosTurn hi lower 2
     else if 1/2 ≤ lo then Exact.Interval.RationalTrig.checkCosTurn lo lower 2
     else decide (lower ≤ -1))

theorem check_sound (lo hi lower : ℚ) (h : check lo hi lower = true)
    {x : ℝ} (hx : (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ)) :
    (lower : ℝ) ≤ Real.cos (2*Real.pi*x) := by
  have hsplit : decide (0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 1) = true ∧
      (if hi ≤ 1/2 then Exact.Interval.RationalTrig.checkCosTurn hi lower 2
       else if 1/2 ≤ lo then Exact.Interval.RationalTrig.checkCosTurn lo lower 2
       else decide (lower ≤ -1)) = true := by
    simpa only [check, Bool.and_eq_true] using h
  have hbox : 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 1 := by
    simpa only [decide_eq_true_eq] using hsplit.1
  by_cases hh : hi ≤ 1/2
  · have hc : Exact.Interval.RationalTrig.checkCosTurn hi lower 2 = true := by
      simpa only [check, ite_eq_left hh] using hsplit.2
    have hbase := (Exact.Interval.RationalTrig.cosTurnBounds_sound hi lower 2 hc).1
    have hl0 : (0 : ℝ) ≤ lo := by exact_mod_cast hbox.1
    have hhR : (hi : ℝ) ≤ 1/2 := by
      have hcast : (hi : ℝ) ≤ ((1/2 : ℚ) : ℝ) := by exact_mod_cast hh
      norm_num at hcast ⊢
      exact hcast
    exact hbase.trans (turn_antitone (hl0.trans hx.1) hx.2 hhR)
  · by_cases hl : 1/2 ≤ lo
    · have hc : Exact.Interval.RationalTrig.checkCosTurn lo lower 2 = true := by
        simpa only [check, ite_eq_right hh, ite_eq_left hl] using hsplit.2
      have hbase := (Exact.Interval.RationalTrig.cosTurnBounds_sound lo lower 2 hc).1
      have hh1 : (hi : ℝ) ≤ 1 := by exact_mod_cast hbox.2.2
      have hlR : (1/2 : ℝ) ≤ lo := by
        have hcast : ((1/2 : ℚ) : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hl
        norm_num at hcast ⊢
        exact hcast
      exact hbase.trans (turn_monotone hlR hx.1 (hx.2.trans hh1))
    · have hm : lower ≤ -1 := by
        simpa only [check, ite_eq_right hh, ite_eq_right hl, decide_eq_true_eq] using hsplit.2
      have hmR : (lower : ℝ) ≤ -1 := by exact_mod_cast hm
      exact hmR.trans (Real.neg_one_le_cos _)

/-- The turn-domain checker supplies the full radian curvature premise
of the existing continuous tangent theorem. -/
theorem radian_check_sound (lo hi lower : ℚ) (h : check lo hi lower = true)
    {y : ℝ} (hy : 2*Real.pi*(lo : ℝ) ≤ y ∧ y ≤ 2*Real.pi*(hi : ℝ)) :
    (lower : ℝ) ≤ Real.cos y := by
  have hp : 0 < 2*Real.pi := by positivity
  have hxy : (lo : ℝ) ≤ y/(2*Real.pi) ∧ y/(2*Real.pi) ≤ (hi : ℝ) := by
    constructor
    · apply (le_div_iff₀ hp).2
      nlinarith [hy.1]
    · apply (div_le_iff₀ hp).2
      nlinarith [hy.2]
  have hc := check_sound lo hi lower h hxy
  have hid : 2*Real.pi*(y/(2*Real.pi)) = y := by field_simp [ne_of_gt hp]
  simpa only [hid] using hc

/-- Multiplying by a positive conductance produces the exact turn-scale
Hessian coefficient 8π² k m. The case k=0 is included. -/
theorem pair_tangent (lo hi lower : ℚ) (h : check lo hi lower = true)
    (k a x : ℝ) (hk : 0 ≤ k)
    (ha : (lo : ℝ) ≤ a ∧ a ≤ (hi : ℝ))
    (hx : (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ)) :
    2*k*(1-Real.cos (2*Real.pi*a)) +
      4*Real.pi*k*Real.sin (2*Real.pi*a)*(x-a) +
      (8*Real.pi^2*k*(lower : ℝ)/2)*(x-a)^2 ≤
    2*k*(1-Real.cos (2*Real.pi*x)) := by
  have hp : 0 ≤ 2*Real.pi := by positivity
  have ht := DiskCovering.Energy.Analytic.RadianCosineEnvelope.oneSubCos_ge_tangent_of_interval_curvature
    (mul_le_mul_of_nonneg_left ha.1 hp) (mul_le_mul_of_nonneg_left ha.2 hp)
    (mul_le_mul_of_nonneg_left hx.1 hp) (mul_le_mul_of_nonneg_left hx.2 hp)
    (fun y hy => radian_check_sound lo hi lower h hy)
  have hm := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*k by positivity)
  calc
    2*k*(1-Real.cos (2*Real.pi*a)) +
        4*Real.pi*k*Real.sin (2*Real.pi*a)*(x-a) +
        (8*Real.pi^2*k*(lower : ℝ)/2)*(x-a)^2 =
      2*k*(1-Real.cos (2*Real.pi*a) +
        Real.sin (2*Real.pi*a)*(2*Real.pi*x-2*Real.pi*a) +
        (lower : ℝ)/2*(2*Real.pi*x-2*Real.pi*a)^2) := by ring
    _ ≤ 2*k*(1-Real.cos (2*Real.pi*x)) := hm

end DiskCovering.Energy.Analytic.CosineCurvature

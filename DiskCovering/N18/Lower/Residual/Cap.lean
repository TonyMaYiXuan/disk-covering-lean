module

public import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.Geometry.Basic.Plane
public import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.N18.Lower.Residual.Forest
open Geometry.Basic (dot length sqNorm)

noncomputable def turnPoint (t : ℝ) : Point :=
  (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))

theorem turnPoint_unit (t : ℝ) : length (turnPoint t) = 1 := by
  have h := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  have hn : sqNorm (turnPoint t) = 1 := by
    simp only [sqNorm, turnPoint]
    nlinarith
  simp [length, hn]

theorem turnPoint_dot (s t : ℝ) :
    dot (turnPoint s) (turnPoint t) = Real.cos (2 * Real.pi * (t-s)) := by
  rw [mul_sub, Real.cos_sub]
  simp [turnPoint, dot]
  ring

/-- A closed arc lies in the half plane at its middle.  The assertion includes
both endpoints, including a point lying on a later split plane. -/
theorem arc_midpoint_cap {lo hi t : ℝ} (hlohi : lo ≤ hi)
    (hwidth : hi-lo ≤ 1) (ht : lo ≤ t ∧ t ≤ hi) :
    Real.cos (2 * Real.pi * ((hi-lo)/2)) ≤
      dot (turnPoint ((lo+hi)/2)) (turnPoint t) := by
  rw [turnPoint_dot]
  have hw0 : 0 ≤ 2 * Real.pi * ((hi-lo)/2) := by positivity
  have hwpi : 2 * Real.pi * ((hi-lo)/2) ≤ Real.pi := by
    nlinarith [Real.pi_pos]
  have hd : |2 * Real.pi * (t-(lo+hi)/2)| ≤
      2 * Real.pi * ((hi-lo)/2) := by
    rw [abs_le]
    constructor <;> nlinarith [Real.pi_pos]
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
    (abs_nonneg (2 * Real.pi * (t-(lo+hi)/2))) hwpi hd
  simpa only [Real.cos_abs] using hcos

abbrev QPoint := ℚ × ℚ

def QPoint.real (a : QPoint) : Point := ((a.1 : ℝ), (a.2 : ℝ))

/-- A cap certificate consists entirely of rational inequalities and the
shared Taylor checker.  `eps` bounds each normal-coordinate error. -/
def capCheck (lo hi : ℚ) (a : QPoint) (b eps : ℚ) : Bool :=
  decide (0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 1 ∧ hi-lo ≤ 1 ∧ 0 ≤ eps) &&
  Exact.Interval.RationalTrig.checkCosTurn ((lo+hi)/2) (a.1-eps) (a.1+eps) &&
  Exact.Interval.RationalTrig.checkSinTurn ((lo+hi)/2) (a.2-eps) (a.2+eps) &&
  Exact.Interval.RationalTrig.checkCosTurn ((hi-lo)/2) (b+2*eps) 2

/-- No floating-point trigonometry occurs in the cap theorem: midpoint and
half-width bounds come from `RationalTrig`'s proved Taylor remainder. -/
theorem capCheck_sound {lo hi : ℚ} {a : QPoint} {b eps : ℚ}
    (hc : capCheck lo hi a b eps = true) {t : ℝ}
    (ht : (lo : ℝ) ≤ t ∧ t ≤ (hi : ℝ)) :
    (b : ℝ) ≤ dot a.real (turnPoint t) := by
  have hh : ((
      (0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 1 ∧ hi-lo ≤ 1 ∧ 0 ≤ eps) ∧
      Exact.Interval.RationalTrig.checkCosTurn ((lo+hi)/2) (a.1-eps) (a.1+eps) = true) ∧
      Exact.Interval.RationalTrig.checkSinTurn ((lo+hi)/2) (a.2-eps) (a.2+eps) = true) ∧
      Exact.Interval.RationalTrig.checkCosTurn ((hi-lo)/2) (b+2*eps) 2 = true := by
    simpa only [capCheck, Bool.and_eq_true, decide_eq_true_eq] using hc
  have hcos := Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hh.1.1.2
  have hsin := Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ hh.1.2
  have hwidthcos := (Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hh.2).1
  have hlohi : (lo : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hh.1.1.1.2.1
  have hwidth : (hi : ℝ)-(lo : ℝ) ≤ 1 := by
    exact_mod_cast hh.1.1.1.2.2.2.1
  have heps : (0 : ℝ) ≤ (eps : ℝ) := by
    exact_mod_cast hh.1.1.1.2.2.2.2
  push_cast at hcos hsin hwidthcos
  have hmid := arc_midpoint_cap hlohi hwidth ht
  have hdx : |(a.1 : ℝ)-Real.cos (2*Real.pi*((lo+hi)/2 : ℝ))| ≤ (eps : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [hcos.1, hcos.2]
  have hdy : |(a.2 : ℝ)-Real.sin (2*Real.pi*((lo+hi)/2 : ℝ))| ≤ (eps : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [hsin.1, hsin.2]
  have hcx : |((a.1 : ℝ)-Real.cos (2*Real.pi*((lo+hi)/2 : ℝ))) *
      Real.cos (2*Real.pi*t)| ≤ (eps : ℝ) := by
    rw [abs_mul]
    exact (mul_le_mul hdx (Real.abs_cos_le_one _) (abs_nonneg _) heps).trans_eq
      (mul_one _)
  have hsy : |((a.2 : ℝ)-Real.sin (2*Real.pi*((lo+hi)/2 : ℝ))) *
      Real.sin (2*Real.pi*t)| ≤ (eps : ℝ) := by
    rw [abs_mul]
    exact (mul_le_mul hdy (Real.abs_sin_le_one _) (abs_nonneg _) heps).trans_eq
      (mul_one _)
  have hcxlo := (abs_le.mp hcx).1
  have hsylo := (abs_le.mp hsy).1
  simp only [dot, turnPoint, QPoint.real] at hmid ⊢
  nlinarith

end DiskCovering.N18.Lower.Residual.Forest

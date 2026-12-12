module

public import DiskCovering.N25.Root.ExactRoot
public import DiskCovering.N25.Lower.Candidate.Input
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-!
The original four path-angle constants from the offline certificate generator, with their own
Lean-evaluated rational sine certificates.  The radius used below is the same
N25.radius as the construction.  These statements are quantitative bounds,
not assertions that an arbitrary graph has the required short paths.
-/

namespace DiskCovering.N25.Lower.Classification.AngularCaps
open Root (radius radius_lt_quarter radius_lt_upper)

def upper : ℚ := 23914631173811 / 100000000000000

/-- A 2(k+1)-rod path bounds a circular chord by 2(k+1)r. -/
def cap : Fin 4 → ℚ
  | ⟨0, _⟩ => 768676 / 10000000
  | ⟨1, _⟩ => 1587442 / 10000000
  | ⟨2, _⟩ => 2546858 / 10000000
  | ⟨3, _⟩ => 4058615 / 10000000

def sineLo : Fin 4 → ℚ
  | ⟨0, _⟩ => 2391464391910844 / 10000000000000000
  | ⟨1, _⟩ => 4782927182222888 / 10000000000000000
  | ⟨2, _⟩ => 7174390205668005 / 10000000000000000
  | ⟨3, _⟩ => 9565853280837980 / 10000000000000000

def sineHi (k : Fin 4) : ℚ := sineLo k + 1 / 10000000000000000

def check : Bool :=
  decide (∀ k : Fin 4,
    0 < cap k ∧ cap k < 1/2 ∧ ((k.val + 1 : ℕ) : ℚ) * upper < sineLo k) &&
  (List.finRange 4).all (fun k =>
    Exact.Interval.RationalTrig.checkSinTurn (cap k / 2) (sineLo k) (sineHi k))

/-- Actual rational arithmetic only: no real-valued predicate is evaluated. -/
theorem actual_check : check = true := by decide +kernel

theorem cap_budget : 13 * cap 0 < 1 := by decide +kernel

theorem candidate_cap_binding : DiskCovering.N25.Lower.Candidate.gapCap = cap 0 := by decide +kernel

theorem upper_lt_quarter : upper < 1/4 := by decide +kernel

theorem sine_check (k : Fin 4) :
    Exact.Interval.RationalTrig.checkSinTurn (cap k / 2) (sineLo k) (sineHi k) = true := by
  have h := (Bool.and_eq_true_iff.mp actual_check).2
  exact List.all_eq_true.mp h k (by simp)

theorem finite_facts (k : Fin 4) :
    0 < cap k ∧ cap k < 1/2 ∧ ((k.val + 1 : ℕ) : ℚ) * upper < sineLo k := by
  have h : ∀ k : Fin 4,
      0 < cap k ∧ cap k < 1/2 ∧ ((k.val + 1 : ℕ) : ℚ) * upper < sineLo k :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp actual_check).1
  exact h k

theorem sine_margin (k : Fin 4) :
    ((k.val + 1 : ℕ) : ℝ) * (upper : ℝ) < Real.sin (Real.pi * (cap k : ℝ)) := by
  have hfinite := (finite_facts k).2.2
  have hfiniteR : ((k.val + 1 : ℕ) : ℝ) * (upper : ℝ) < (sineLo k : ℝ) := by
    exact_mod_cast hfinite
  have hsin := (Exact.Interval.RationalTrig.sinTurnBounds_sound (cap k / 2)
    (sineLo k) (sineHi k) (sine_check k)).1
  have harg : 2 * Real.pi * ((cap k / 2 : ℚ) : ℝ) = Real.pi * (cap k : ℝ) := by
    push_cast
    ring
  rw [harg] at hsin
  exact hfiniteR.trans_le hsin

theorem radius_lt_sine_cap (k : Fin 4) :
    ((k.val + 1 : ℕ) : ℝ) * radius < Real.sin (Real.pi * (cap k : ℝ)) := by
  have hu : radius < (upper : ℝ) := by
    simpa [upper] using radius_lt_upper
  have hk : (0 : ℝ) < ((k.val + 1 : ℕ) : ℝ) := by positivity
  exact (mul_lt_mul_of_pos_left hu hk).trans (sine_margin k)

theorem arcsin_lt_cap {r : ℝ} (hr : 0 ≤ r) (hradius : r < radius) :
    Real.arcsin r < Real.pi * (cap 0 : ℝ) := by
  have hrhalf : r < 1/2 := lt_trans hradius (lt_trans radius_lt_quarter (by norm_num))
  have hcap0 : (0 : ℝ) < (cap 0 : ℝ) := by
    exact_mod_cast (finite_facts 0).1
  have hcap1 : (cap 0 : ℝ) < 1/2 := by
    norm_num [cap]
  apply (Real.arcsin_lt_iff_lt_sin
    (show r ∈ Set.Icc (-1 : ℝ) 1 from ⟨by linarith, by linarith⟩)
    (show Real.pi * (cap 0 : ℝ) ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)).2
  have hs := radius_lt_sine_cap (0 : Fin 4)
  norm_num at hs
  exact hradius.trans hs

theorem thirteen_arcsin_lt_pi {r : ℝ} (hr : 0 ≤ r) (hradius : r < radius) :
    13 * Real.arcsin r < Real.pi := by
  have harc := arcsin_lt_cap hr hradius
  have hbudget : (13 : ℝ) * (cap 0 : ℝ) < 1 := by exact_mod_cast cap_budget
  have hmul := mul_lt_mul_of_pos_left hbudget Real.pi_pos
  nlinarith

end DiskCovering.N25.Lower.Classification.AngularCaps

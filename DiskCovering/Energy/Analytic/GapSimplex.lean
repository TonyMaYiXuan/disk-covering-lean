module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic

@[expose] public section

/-! The same gap coordinates work for every retained residual. -/

namespace DiskCovering.Energy.Analytic.GapSimplex
open scoped BigOperators

noncomputable def coordinate {n : ℕ} (cap σ : ℝ) (g : Fin n → ℝ) (i : Fin n) : ℝ :=
  (cap-g i)/σ

theorem coordinate_nonneg {n : ℕ} (cap σ : ℝ) (g : Fin n → ℝ)
    (hσ : 0 < σ) (hupper : ∀ i, g i ≤ cap) (i : Fin n) :
    0 ≤ coordinate cap σ g i :=
  div_nonneg (sub_nonneg.mpr (hupper i)) hσ.le

theorem coordinate_cap {n : ℕ} (cap σ : ℝ) (g : Fin n → ℝ)
    (hσ : 0 < σ) (hlower : ∀ i, 0 ≤ g i) (i : Fin n) :
    coordinate cap σ g i ≤ cap/σ := by
  exact div_le_div_of_nonneg_right (sub_le_self cap (hlower i)) hσ.le

theorem coordinate_sum {n : ℕ} (cap total σ : ℝ) (g : Fin n → ℝ)
    (hσ : 0 < σ) (hdef : σ = (n : ℝ)*cap-total)
    (hsum : ∑ i, g i = total) :
    ∑ i, coordinate cap σ g i = 1 := by
  unfold coordinate
  rw [← Finset.sum_div, Finset.sum_sub_distrib, hsum]
  have hc : (∑ _ : Fin n, cap) = (n : ℝ)*cap := by simp
  rw [hc, ← hdef, div_self hσ.ne']

theorem gap_reconstruct {n : ℕ} (cap σ : ℝ) (g : Fin n → ℝ)
    (hσ : 0 < σ) (i : Fin n) :
    g i = cap-σ*coordinate cap σ g i := by
  unfold coordinate
  field_simp [hσ.ne']
  ring

theorem rational_cap_weaken {n : ℕ} (cap σ a : ℝ) (g : Fin n → ℝ)
    (hσ : 0 < σ) (hlower : ∀ i, 0 ≤ g i) (ha : cap/σ ≤ a) (i : Fin n) :
    coordinate cap σ g i ≤ a :=
  (coordinate_cap cap σ g hσ hlower i).trans ha

def piLower : ℚ := 314159265358979323846/10^20
def piUpper : ℚ := 314159265358979323847/10^20
def gapCap : ℚ := 19489/25000

theorem pi_bounds : (piLower : ℝ) < Real.pi ∧ Real.pi < (piUpper : ℝ) := by
  constructor
  · calc
      (piLower : ℝ) = 3.14159265358979323846 := by norm_num [piLower]
      _ < Real.pi := Real.pi_gt_d20
  · calc
      Real.pi < 3.14159265358979323847 := Real.pi_lt_d20
      _ = (piUpper : ℝ) := by norm_num [piUpper]

theorem slack_pos (n : ℕ) (hn : n = 9 ∨ n = 10) :
    0 < (n : ℝ)*(gapCap : ℝ)-2*Real.pi := by
  have hp := Real.pi_lt_d2
  rcases hn with rfl | rfl <;> norm_num [gapCap] at * <;> linarith

theorem gap_simplex_radius_bounds (n : ℕ) (hn : n = 9 ∨ n = 10) :
    0 < ((n : ℝ)*(gapCap : ℝ)-2*Real.pi)/2 ∧
    ((((n : ℚ)*gapCap-2*piUpper)/2 : ℚ) : ℝ) ≤
      ((n : ℝ)*(gapCap : ℝ)-2*Real.pi)/2 ∧
    ((n : ℝ)*(gapCap : ℝ)-2*Real.pi)/2 ≤
      ((((n : ℚ)*gapCap-2*piLower)/2 : ℚ) : ℝ) := by
  have hp := pi_bounds
  refine ⟨div_pos (slack_pos n hn) (by norm_num), ?_, ?_⟩
  · push_cast
    linarith [hp.2]
  · push_cast
    linarith [hp.1]


end DiskCovering.Energy.Analytic.GapSimplex

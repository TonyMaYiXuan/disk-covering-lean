module

public import DiskCovering.Exact.Interval.RationalTrigBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-!
A complete finite proof of the F/G loss bound in the radial coordinate.
The 24 closed cells cover [5/2,7/2].  On each cell inverse monotonicity is
used in the appropriate direction.  No derivative of the difference is
needed, and these are interval bounds rather than sampled values.
-/

namespace DiskCovering.N19.Lower.Energy.Scalar.CapacityGapCore

structure Row where
  lowerF : ℚ
  upperG : ℚ
  deriving DecidableEq, Repr

abbrev Certificate := Fin 24 → Row

def lower (i : Fin 24) : ℚ := 5 / 2 + (i.val : ℚ) / 24
def upper (i : Fin 24) : ℚ := lower i + 1 / 24

def Facts (i : Fin 24) (c : Row) : Prop :=
  2 < lower i ∧ lower i ≤ upper i ∧
  0 ≤ c.lowerF ∧ c.lowerF ≤ 1 / 2 ∧
  0 ≤ c.upperG ∧ c.upperG ≤ 1 / 2 ∧ c.upperG - c.lowerF < 1 / 14

instance (i : Fin 24) (c : Row) : Decidable (Facts i c) := by
  unfold Facts
  infer_instance

def checkRow (i : Fin 24) (c : Row) : Bool :=
  (decide (Facts i c) &&
    Exact.Interval.RationalTrig.checkSinTurn (c.lowerF / 2) 0 (1 / (upper i - 1))) &&
    Exact.Interval.RationalTrig.checkSinTurn (c.upperG / 2) (2 / lower i) 1

def check (c : Certificate) : Bool := decide (∀ i, checkRow i (c i) = true)

theorem row_checked {c : Certificate} (hc : check c = true) (i : Fin 24) :
    checkRow i (c i) = true := by
  unfold check at hc
  exact (of_decide_eq_true hc) i

noncomputable section

private theorem real_unit_cells (n : ℕ) : ∀ {x : ℝ},
    0 < n → 0 ≤ x → x ≤ (n : ℝ) →
    ∃ i : Fin n, (i.val : ℝ) ≤ x ∧ x ≤ (i.val : ℝ) + 1 := by
  induction n with
  | zero => intro x hn; omega
  | succ n ih =>
    intro x _hn hx0 hxn
    by_cases hnle : (n : ℝ) ≤ x
    · refine ⟨⟨n, by omega⟩, hnle, ?_⟩
      simpa only [Nat.cast_add, Nat.cast_one] using hxn
    · have hn : 0 < n := by
        by_contra h
        have he : n = 0 := by omega
        subst n
        simp only [Nat.cast_zero] at hnle
        exact hnle hx0
      obtain ⟨i, hi⟩ := ih hn hx0 (le_of_not_ge hnle)
      exact ⟨i.castSucc, by simpa using hi⟩

theorem grid_covers {t : ℝ} (ht : t ∈ Set.Icc (5 / 2 : ℝ) (7 / 2)) :
    ∃ i : Fin 24, (lower i : ℝ) ≤ t ∧ t ≤ (upper i : ℝ) := by
  obtain ⟨i, hi⟩ := real_unit_cells 24 (x := 24 * (t - 5 / 2))
    (by decide) (by linarith [ht.1]) (by norm_num; linarith [ht.2])
  refine ⟨i, ?_, ?_⟩ <;> norm_num [lower, upper] <;> linarith [hi.1, hi.2]

theorem row_sound {i : Fin 24} {c : Row} (hc : checkRow i c = true)
    {t : ℝ} (ht : (lower i : ℝ) ≤ t ∧ t ≤ (upper i : ℝ)) :
    Real.arcsin (2 / t) / Real.pi <
      Real.arcsin (1 / (t - 1)) / Real.pi + 1 / 14 := by
  unfold checkRow at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hlo, _horder, hf0, hf1, hg0, hg1, hgap⟩ := of_decide_eq_true hc.1.1
  have hloR : (2 : ℝ) < (lower i : ℝ) := by exact_mod_cast hlo
  have ht2 : 2 < t := hloR.trans_le ht.1
  have hf0R : (0 : ℝ) ≤ c.lowerF := by exact_mod_cast hf0
  have hf1R : (c.lowerF : ℝ) ≤ 1 / 2 := by
    have hcast : (c.lowerF : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hf1
    norm_num at hcast ⊢
    exact hcast
  have hg0R : (0 : ℝ) ≤ c.upperG := by exact_mod_cast hg0
  have hg1R : (c.upperG : ℝ) ≤ 1 / 2 := by
    have hcast : (c.upperG : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hg1
    norm_num at hcast ⊢
    exact hcast
  have hgapR : (c.upperG : ℝ) - (c.lowerF : ℝ) < 1 / 14 := by
    have hcast : ((c.upperG - c.lowerF : ℚ) : ℝ) < ((1 / 14 : ℚ) : ℝ) := by
      exact_mod_cast hgap
    push_cast at hcast
    norm_num at hcast ⊢
    exact hcast
  have hsF := (Exact.Interval.RationalTrig.sinTurnBounds_sound
    (c.lowerF / 2) 0 (1 / (upper i - 1)) hc.1.2).2
  have hsG := (Exact.Interval.RationalTrig.sinTurnBounds_sound
    (c.upperG / 2) (2 / lower i) 1 hc.2).1
  have heF : 2 * Real.pi * ((c.lowerF / 2 : ℚ) : ℝ) =
      Real.pi * (c.lowerF : ℝ) := by push_cast; ring
  have heG : 2 * Real.pi * ((c.upperG / 2 : ℚ) : ℝ) =
      Real.pi * (c.upperG : ℝ) := by push_cast; ring
  rw [heF] at hsF
  rw [heG] at hsG
  push_cast at hsF hsG
  have hratioF : 1 / ((upper i : ℝ) - 1) ≤ 1 / (t - 1) :=
    one_div_le_one_div_of_le (by linarith) (by linarith [ht.2])
  have hratioG : 2 / t ≤ 2 / (lower i : ℝ) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith [ht.1]
  have hF := Real.arcsin_le_arcsin (hsF.trans hratioF)
  have hG := Real.arcsin_le_arcsin (hratioG.trans hsG)
  rw [Real.arcsin_sin (by nlinarith [Real.pi_pos] :
    -(Real.pi / 2) ≤ Real.pi * (c.lowerF : ℝ))
    (by nlinarith [Real.pi_pos] : Real.pi * (c.lowerF : ℝ) ≤ Real.pi / 2)] at hF
  rw [Real.arcsin_sin (by nlinarith [Real.pi_pos] :
    -(Real.pi / 2) ≤ Real.pi * (c.upperG : ℝ))
    (by nlinarith [Real.pi_pos] : Real.pi * (c.upperG : ℝ) ≤ Real.pi / 2)] at hG
  have hF' : (c.lowerF : ℝ) ≤ Real.arcsin (1 / (t - 1)) / Real.pi :=
    (le_div_iff₀ Real.pi_pos).mpr (by nlinarith)
  have hG' : Real.arcsin (2 / t) / Real.pi ≤ (c.upperG : ℝ) :=
    (div_le_iff₀ Real.pi_pos).mpr (by nlinarith)
  linarith

theorem sound {c : Certificate} (hc : check c = true)
    {t : ℝ} (ht : t ∈ Set.Icc (5 / 2 : ℝ) (7 / 2)) :
    Real.arcsin (2 / t) / Real.pi <
      Real.arcsin (1 / (t - 1)) / Real.pi + 1 / 14 := by
  obtain ⟨i, hi⟩ := grid_covers ht
  exact row_sound (row_checked hc i) hi

end
end DiskCovering.N19.Lower.Energy.Scalar.CapacityGapCore

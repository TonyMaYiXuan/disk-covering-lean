module

public import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.Exact.Interval.IntervalArithmetic

@[expose] public section

/-! The complete cosine range on a closed subinterval of one turn.
Only the two rational endpoints and the possible half-turn minimum occur.
This is an analytic interval theorem, not a sampling argument. -/

namespace DiskCovering.Exact.Interval.UnitTurnCosine


def bounds (lo hi : ℚ) : Bounds :=
  ⟨if lo ≤ 1/2 ∧ 1/2 ≤ hi then -1
    else min (DiskCovering.Exact.Interval.RationalTrig.cosTurnBounds lo).1
      (DiskCovering.Exact.Interval.RationalTrig.cosTurnBounds hi).1,
   max (DiskCovering.Exact.Interval.RationalTrig.cosTurnBounds lo).2
     (DiskCovering.Exact.Interval.RationalTrig.cosTurnBounds hi).2⟩

def check (lo hi lower upper : ℚ) : Bool :=
  decide (0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 1 ∧
    lower ≤ (bounds lo hi).lo ∧ (bounds lo hi).hi ≤ upper)

noncomputable section

theorem reflect (u : ℝ) :
    Real.cos (2 * Real.pi * (1-u)) = Real.cos (2 * Real.pi * u) := by
  rw [show 2 * Real.pi * (1-u) = 2 * Real.pi - 2 * Real.pi * u by ring,
    Real.cos_sub]
  simp

theorem antitone_half {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1/2) :
    Real.cos (2 * Real.pi * v) ≤ Real.cos (2 * Real.pi * u) := by
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · positivity
  · have hs := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*Real.pi)
    nlinarith only [hs]
  · exact mul_le_mul_of_nonneg_left huv (by positivity)

theorem monotone_half {u v : ℝ}
    (hu : 1/2 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    Real.cos (2 * Real.pi * u) ≤ Real.cos (2 * Real.pi * v) := by
  rw [← reflect u, ← reflect v]
  apply antitone_half
  · linarith
  · linarith
  · linarith

theorem bounds_sound (lo hi : ℚ)
    (hlo : 0 ≤ lo) (horder : lo ≤ hi) (hhi : hi ≤ 1)
    (u : ℝ) (hu : (lo : ℝ) ≤ u ∧ u ≤ (hi : ℝ)) :
    Contains (bounds lo hi) (Real.cos (2 * Real.pi * u)) := by
  have hloR : (0 : ℝ) ≤ lo := by exact_mod_cast hlo
  have hhiR : (hi : ℝ) ≤ 1 := by exact_mod_cast hhi
  have hlohi : (lo : ℝ) ≤ hi := by exact_mod_cast horder
  have cl := DiskCovering.Exact.Interval.RationalTrig.cosTurn_enclosed lo ⟨hlo, horder.trans hhi⟩
  have ch := DiskCovering.Exact.Interval.RationalTrig.cosTurn_enclosed hi ⟨hlo.trans horder, hhi⟩
  constructor
  · by_cases hm : lo ≤ 1/2 ∧ 1/2 ≤ hi
    · simpa [bounds, hm, ← one_div] using Real.neg_one_le_cos (2 * Real.pi * u)
    · have hlower : (bounds lo hi).lo ≤ (DiskCovering.Exact.Interval.RationalTrig.cosTurnBounds lo).1 := by
        simp only [bounds, hm, ↓reduceIte]
        exact min_le_left _ _
      have hupper : (bounds lo hi).lo ≤ (DiskCovering.Exact.Interval.RationalTrig.cosTurnBounds hi).1 := by
        simp only [bounds, hm, ↓reduceIte]
        exact min_le_right _ _
      by_cases hh : hi ≤ 1/2
      · have hhR : (hi : ℝ) ≤ 1/2 := by
          have hhR := (Rat.cast_le (K := ℝ)).mpr hh
          norm_num at hhR ⊢
          exact hhR
        exact (show ((bounds lo hi).lo : ℝ) ≤
          (DiskCovering.Exact.Interval.RationalTrig.cosTurnBounds hi).1 by exact_mod_cast hupper).trans
          (ch.1.trans (antitone_half (hloR.trans hu.1) hu.2 hhR))
      · have hl : 1/2 ≤ lo := by
          have hnot : ¬ lo ≤ 1/2 := fun h => hm ⟨h, le_of_not_ge hh⟩
          exact le_of_not_ge hnot
        have hlR : (1/2 : ℝ) ≤ lo := by
          have hlR := (Rat.cast_le (K := ℝ)).mpr hl
          norm_num at hlR ⊢
          exact hlR
        exact (show ((bounds lo hi).lo : ℝ) ≤
          (DiskCovering.Exact.Interval.RationalTrig.cosTurnBounds lo).1 by exact_mod_cast hlower).trans
          (cl.1.trans (monotone_half hlR hu.1 (hu.2.trans hhiR)))
  · have hlower : (DiskCovering.Exact.Interval.RationalTrig.cosTurnBounds lo).2 ≤ (bounds lo hi).hi :=
      le_max_left _ _
    have hupper : (DiskCovering.Exact.Interval.RationalTrig.cosTurnBounds hi).2 ≤ (bounds lo hi).hi :=
      le_max_right _ _
    by_cases hm : u ≤ 1/2
    · exact (antitone_half hloR hu.1 hm).trans
        (cl.2.trans (by exact_mod_cast hlower))
    · exact (monotone_half (le_of_not_ge hm) hu.2 hhiR).trans
        (ch.2.trans (by exact_mod_cast hupper))

theorem sound (lo hi lower upper : ℚ)
    (h : check lo hi lower upper = true)
    (u : ℝ) (hu : (lo : ℝ) ≤ u ∧ u ≤ (hi : ℝ)) :
    (lower : ℝ) ≤ Real.cos (2 * Real.pi * u) ∧
      Real.cos (2 * Real.pi * u) ≤ (upper : ℝ) := by
  rcases of_decide_eq_true h with ⟨hlo,horder,hhi,hL,hU⟩
  have hc := bounds_sound lo hi hlo horder hhi u hu
  exact ⟨(show (lower : ℝ) ≤ (bounds lo hi).lo by exact_mod_cast hL).trans hc.1,
    hc.2.trans (by exact_mod_cast hU)⟩

/-- Original residual modes have nonpositive phases. Negation preserves
the cosine, so their entire closed interval is covered by the same theorem. -/
theorem negative_sound (lo hi lower upper : ℚ)
    (h : check (-hi) (-lo) lower upper = true)
    (u : ℝ) (hu : (lo : ℝ) ≤ u ∧ u ≤ (hi : ℝ)) :
    (lower : ℝ) ≤ Real.cos (2 * Real.pi * u) ∧
      Real.cos (2 * Real.pi * u) ≤ (upper : ℝ) := by
  have hn : ((-hi : ℚ) : ℝ) ≤ -u ∧ -u ≤ ((-lo : ℚ) : ℝ) := by
    push_cast
    constructor <;> linarith [hu.1,hu.2]
  simpa only [mul_neg, Real.cos_neg] using sound (-hi) (-lo) lower upper h (-u) hn

end
end DiskCovering.Exact.Interval.UnitTurnCosine

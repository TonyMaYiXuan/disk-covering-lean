module

public import DiskCovering.N16.Lower.Candidate.QuinticCanonicalBinding

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace DiskCovering.N16.Lower.Candidate.QuinticFourierSemantics

open DiskCovering.N16.Root

noncomputable section

open scoped BigOperators
open Energy.Harmonic.HarmonicFourier
open DiskCovering.N16.Lower.Candidate.QuinticData
open DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast
open DiskCovering.N16.Lower.Candidate.QuinticFourierBinding
open DiskCovering.N16.Lower.Candidate.QuinticCanonicalBinding

abbrev ModeIndex := Fin 2278
abbrev AnchorIndex := Fin 12

theorem pair_sum_reorder (m : ModeIndex) :
    (∑ e : Fin 54, ∑ i : AnchorIndex, ∑ j : AnchorIndex,
      if DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency i j = (modes m).frequency then
        rationalWeight e * rationalDifference e i * rationalDifference e j else 0) =
      ∑ i : AnchorIndex, ∑ j : AnchorIndex,
        if DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency i j = (modes m).frequency then
          rationalPairWork i j else 0 := by
  classical
  simp only [rationalPairWork]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency i j =
      (modes m).frequency
  · simp [h]
  · simp [h]

theorem quartic_sum_reorder (m : ModeIndex) :
    (∑ e : Fin 54, ∑ i : AnchorIndex, ∑ j : AnchorIndex,
      ∑ k : AnchorIndex, ∑ l : AnchorIndex,
      if DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency i j k l =
          (modes m).frequency then
        rationalWeight e * rationalDifference e i * rationalDifference e j *
          rationalDifference e k * rationalDifference e l else 0) =
      ∑ i : AnchorIndex, ∑ j : AnchorIndex, ∑ k : AnchorIndex, ∑ l : AnchorIndex,
        if DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency i j k l =
            (modes m).frequency then rationalQuarticWork i j k l else 0 := by
  classical
  simp only [rationalQuarticWork]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l hl
  by_cases h : DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency i j k l =
      (modes m).frequency
  · simp [h]
  · simp [h]

theorem pair_sum_reorder_scaled (m : ModeIndex) :
    (∑ e : Fin 54, ∑ i : AnchorIndex, ∑ j : AnchorIndex,
      if DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency i j = (modes m).frequency then
        (7/10 : ℚ) * rationalWeight e * rationalDifference e i *
          rationalDifference e j else 0) =
      (7/10 : ℚ) *
        (∑ i : AnchorIndex, ∑ j : AnchorIndex,
          if DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency i j = (modes m).frequency then
            rationalPairWork i j else 0) := by
  calc
    _ = (7/10 : ℚ) *
        (∑ e : Fin 54, ∑ i : AnchorIndex, ∑ j : AnchorIndex,
          if DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency i j = (modes m).frequency then
            rationalWeight e * rationalDifference e i * rationalDifference e j else 0) := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency i j =
          (modes m).frequency <;> simp [h]; ring
    _ = _ := by rw [pair_sum_reorder]

theorem quartic_sum_reorder_scaled (m : ModeIndex) :
    (∑ e : Fin 54, ∑ i : AnchorIndex, ∑ j : AnchorIndex,
      ∑ k : AnchorIndex, ∑ l : AnchorIndex,
      if DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency i j k l =
          (modes m).frequency then
        (3/20 : ℚ) / rationalTarget * rationalWeight e * rationalDifference e i *
          rationalDifference e j * rationalDifference e k * rationalDifference e l else 0) =
      (3/20 : ℚ) / rationalTarget *
        (∑ i : AnchorIndex, ∑ j : AnchorIndex, ∑ k : AnchorIndex, ∑ l : AnchorIndex,
          if DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency i j k l =
              (modes m).frequency then rationalQuarticWork i j k l else 0) := by
  calc
    _ = (3/20 : ℚ) / rationalTarget *
        (∑ e : Fin 54, ∑ i : AnchorIndex, ∑ j : AnchorIndex,
          ∑ k : AnchorIndex, ∑ l : AnchorIndex,
          if DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency i j k l =
              (modes m).frequency then
            rationalWeight e * rationalDifference e i * rationalDifference e j *
              rationalDifference e k * rationalDifference e l else 0) := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro l hl
      by_cases h : DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency i j k l =
          (modes m).frequency <;> simp [h]; ring
    _ = _ := by rw [quartic_sum_reorder]

def groupedCoefficientCorrect (m : ModeIndex) : ℚ :=
  (7/10 : ℚ) *
      (∑ i : AnchorIndex, ∑ j : AnchorIndex,
        if DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency i j =
            (modes m).frequency then rationalPairWork i j else 0) +
    (3/20 : ℚ) / rationalTarget *
      (∑ i : AnchorIndex, ∑ j : AnchorIndex, ∑ k : AnchorIndex, ∑ l : AnchorIndex,
        if DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency i j k l =
            (modes m).frequency then rationalQuarticWork i j k l else 0)

theorem slow_eq_grouped (m : ModeIndex) :
    slowFourierCoefficient m = groupedCoefficientCorrect m := by
  simp only [slowFourierCoefficient, fourierCoefficients, coefficients,
    quadraticCoefficients, quarticCoefficients, Finsupp.add_apply]
  simp_rw [pair_canonical_binding, quartic_canonical_binding]
  simp [Finsupp.single_apply]
  unfold groupedCoefficientCorrect
  have hcoef : (1 - 2 * (3/20 : ℚ)) = 7/10 := by norm_num
  rw [hcoef]
  rw [pair_sum_reorder_scaled m, quartic_sum_reorder_scaled m]

end
end DiskCovering.N16.Lower.Candidate.QuinticFourierSemantics

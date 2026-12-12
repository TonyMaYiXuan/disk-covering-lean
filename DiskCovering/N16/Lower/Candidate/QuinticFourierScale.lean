module

public import DiskCovering.N16.Lower.Candidate.QuinticQuarticGrouping
meta import DiskCovering.N16.Lower.Candidate.QuinticQuarticGrouping

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace DiskCovering.N16.Lower.Candidate.QuinticFourierScale

open DiskCovering.N16.Root

open scoped BigOperators
open Exact.Matrix.FiniteMatrixCertificate
open DiskCovering.N16.Lower.Candidate.IntegerCertificate
open DiskCovering.N16.Lower.Candidate.IntegerInput
open DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast
open DiskCovering.N16.Lower.Candidate.QuinticFourierBinding
open DiskCovering.N16.Lower.Candidate.QuinticQuarticGrouping

abbrev ModeIndex := Fin 2278
abbrev AnchorIndex := Fin 12

def quarticGroupedFast (m : ModeIndex) : Int :=
  (quarticReferenceArray quarticModeIndices)[m.val]!

def coefficientScaleCheck : Bool :=
  let q := quarticGroupedFast
  allFin (fun m : ModeIndex =>
    decide (coefficientNumerators[m.val]! =
      14 * DiskCovering.N16.Lower.Candidate.IntegerInput.target * scaleInt * pairNumerators[m.val]! +
        3 * q m))

theorem coefficient_numerator_scale (m : ModeIndex) :
    coefficientNumerators[m.val]! =
      14 * DiskCovering.N16.Lower.Candidate.IntegerInput.target * scaleInt * pairNumerators[m.val]! +
        3 * quarticGroupedFast m := by
  unfold quarticGroupedFast
  rw [← quartic_accumulator_binding]
  exact coefficientNumerators_get m

theorem coefficientScaleCheck_true : coefficientScaleCheck = true := by
  unfold coefficientScaleCheck
  dsimp only
  exact (allFin_eq_true_iff (P := fun m : ModeIndex =>
    decide (coefficientNumerators[m.val]! =
      14 * DiskCovering.N16.Lower.Candidate.IntegerInput.target * scaleInt * pairNumerators[m.val]! +
        3 * quarticGroupedFast m) = true)).mpr
      (fun m => decide_eq_true (coefficient_numerator_scale m))

theorem rationalPairWork_scale (i j : AnchorIndex) :
    rationalPairWork i j =
      (pairWork i j : ℚ) / (scaleInt : ℚ)^3 := by
  unfold rationalPairWork rationalWeight rationalDifference pairWork
  have hterm (e : Fin 54) :
      (weightInt e : ℚ) / (scaleInt : ℚ) *
          ((deltaInt e i : ℚ) / (scaleInt : ℚ)) *
          ((deltaInt e j : ℚ) / (scaleInt : ℚ)) =
        ((weightInt e * deltaInt e i * deltaInt e j : Int) : ℚ) /
          (scaleInt : ℚ)^3 := by
    push_cast
    field_simp
  rw [Int.cast_sum]
  have hsum := Finset.sum_div (Finset.univ : Finset (Fin 54))
    (fun e => ((weightInt e * deltaInt e i * deltaInt e j : Int) : ℚ))
    ((scaleInt : ℚ)^3)
  rw [hsum]
  apply Finset.sum_congr rfl
  intro e he
  exact hterm e

theorem rationalQuarticWork_scale (i j k l : AnchorIndex) :
    rationalQuarticWork i j k l =
      (quarticWork i j k l : ℚ) / (scaleInt : ℚ)^5 := by
  unfold rationalQuarticWork rationalWeight rationalDifference quarticWork
  have hterm (e : Fin 54) :
      (weightInt e : ℚ) / (scaleInt : ℚ) *
          ((deltaInt e i : ℚ) / (scaleInt : ℚ)) *
          ((deltaInt e j : ℚ) / (scaleInt : ℚ)) *
          ((deltaInt e k : ℚ) / (scaleInt : ℚ)) *
          ((deltaInt e l : ℚ) / (scaleInt : ℚ)) =
        ((weightInt e * deltaInt e i * deltaInt e j * deltaInt e k *
            deltaInt e l : Int) : ℚ) /
          (scaleInt : ℚ)^5 := by
    push_cast
    field_simp
  rw [Int.cast_sum]
  have hsum := Finset.sum_div (Finset.univ : Finset (Fin 54))
    (fun e => ((weightInt e * deltaInt e i * deltaInt e j * deltaInt e k *
      deltaInt e l : Int) : ℚ))
    ((scaleInt : ℚ)^5)
  rw [hsum]
  apply Finset.sum_congr rfl
  intro e he
  exact hterm e

theorem fast_coefficient_scale (m : ModeIndex) :
    fastCoefficient m =
      (7/10 : ℚ) * (pairNumerators[m.val]! : ℚ) / (scaleInt : ℚ)^3 +
      (3/20 : ℚ) / ((DiskCovering.N16.Lower.Candidate.IntegerInput.target : ℚ) / (scaleInt : ℚ)) *
        (quarticGroupedFast m : ℚ) / (scaleInt : ℚ)^5 := by
  unfold fastCoefficient
  rw [coefficient_numerator_scale m]
  have hscale : (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) =
      (scaleInt : ℚ) := by
    norm_num [DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat, scaleInt]
  have hq : (scaleInt : ℚ) ≠ 0 := by
    norm_num [scaleInt, scaleNat]
  have ht : (DiskCovering.N16.Lower.Candidate.IntegerInput.target : ℚ) ≠ 0 := by
    norm_num [DiskCovering.N16.Lower.Candidate.IntegerInput.target]
  rw [hscale]
  field_simp [hq, ht]
  push_cast
  ring

end DiskCovering.N16.Lower.Candidate.QuinticFourierScale

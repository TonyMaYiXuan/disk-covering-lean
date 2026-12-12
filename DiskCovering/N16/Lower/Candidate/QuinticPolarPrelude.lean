module

public import DiskCovering.N16.Lower.Candidate.QuinticFourierCompleteBinding

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace DiskCovering.N16.Lower.Candidate.QuinticPolarPrelude

open DiskCovering.N16.Root

noncomputable section

open scoped BigOperators

open DiskCovering.N16.Lower.Candidate.Input
open DiskCovering.N16.Lower.Candidate.QuinticData
open DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics
open DiskCovering.N16.Lower.Candidate.QuinticFourierBinding
open DiskCovering.N16.Lower.Candidate.QuinticFourierCompleteBinding

abbrev ModeIndex := Fin 2278
abbrev AnchorIndex := Fin 12

def modeAmplitude (m : ModeIndex) : ℝ :=
  -(slowFourierCoefficient m) * (modeParitySign m : ℝ)

theorem mode_amplitude_cos_sin_error (m : ModeIndex) :
    |((modes m).u : ℝ) /
          (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.modeCoefficientScale : ℝ) -
        modeAmplitude m * Real.cos (modePhase m)| ≤
      (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.modeCoefficientError : ℝ) +
        |slowFourierCoefficient m| *
          (Exact.Interval.RationalTrig.radianError : ℝ) ∧
    |((modes m).v : ℝ) /
          (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.modeCoefficientScale : ℝ) -
        (-modeAmplitude m * Real.sin (modePhase m))| ≤
      (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.modeCoefficientError : ℝ) +
        |slowFourierCoefficient m| *
          (Exact.Interval.RationalTrig.radianError : ℝ) := by
  have h := slow_mode_coefficient_approx m
  dsimp [modeAmplitude]
  constructor
  · simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
      mul_comm, mul_left_comm, mul_assoc] using h.1
  · simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
      mul_comm, mul_left_comm, mul_assoc] using h.2

theorem mode_vertex_scaled (m : ModeIndex) (i : AnchorIndex) :
    modeVertex m i =
      (if ((modes m).positive / 2^i.val) % 2 = 1 then (1 : ℝ)
       else if ((modes m).negative / 2^i.val) % 2 = 1 then -1 else 0) *
        (DiskCovering.N16.Lower.Candidate.simplexSurplus * modeRadius m / 2) := by
  have h := mode_vertex_shape m i
  unfold modeVertex
  by_cases hp : ((modes m).positive / 2^i.val) % 2 = 1
  · have h' : 2 * (modeCenter m : ℝ) - 2 * (modeTail m i : ℝ) =
        (1 : ℝ) * modeRadius m := by
      simpa [hp] using h
    have hcalc :
        DiskCovering.N16.Lower.Candidate.simplexSurplus * ((modeCenter m : ℝ) - (modeTail m i : ℝ)) =
          (1 : ℝ) * (DiskCovering.N16.Lower.Candidate.simplexSurplus * modeRadius m / 2) := by
      calc
        DiskCovering.N16.Lower.Candidate.simplexSurplus * ((modeCenter m : ℝ) - (modeTail m i : ℝ)) =
            DiskCovering.N16.Lower.Candidate.simplexSurplus *
              ((2 * (modeCenter m : ℝ) - 2 * (modeTail m i : ℝ)) / 2) := by ring
        _ = DiskCovering.N16.Lower.Candidate.simplexSurplus * ((1 : ℝ) * modeRadius m / 2) := by rw [h']
        _ = (1 : ℝ) * (DiskCovering.N16.Lower.Candidate.simplexSurplus * modeRadius m / 2) := by ring
    simpa [hp] using hcalc
  · by_cases hn : ((modes m).negative / 2^i.val) % 2 = 1
    · have h' : 2 * (modeCenter m : ℝ) - 2 * (modeTail m i : ℝ) =
          (-1 : ℝ) * modeRadius m := by
        simpa [hp, hn] using h
      have hcalc :
          DiskCovering.N16.Lower.Candidate.simplexSurplus * ((modeCenter m : ℝ) - (modeTail m i : ℝ)) =
            (-1 : ℝ) * (DiskCovering.N16.Lower.Candidate.simplexSurplus * modeRadius m / 2) := by
        calc
          DiskCovering.N16.Lower.Candidate.simplexSurplus * ((modeCenter m : ℝ) - (modeTail m i : ℝ)) =
              DiskCovering.N16.Lower.Candidate.simplexSurplus *
                ((2 * (modeCenter m : ℝ) - 2 * (modeTail m i : ℝ)) / 2) := by ring
          _ = DiskCovering.N16.Lower.Candidate.simplexSurplus * ((-1 : ℝ) * modeRadius m / 2) := by rw [h']
          _ = (-1 : ℝ) * (DiskCovering.N16.Lower.Candidate.simplexSurplus * modeRadius m / 2) := by ring
      simpa [hp, hn] using hcalc
    · have h' : 2 * (modeCenter m : ℝ) - 2 * (modeTail m i : ℝ) =
          (0 : ℝ) := by
        simpa [hp, hn] using h
      have hcalc :
          DiskCovering.N16.Lower.Candidate.simplexSurplus * ((modeCenter m : ℝ) - (modeTail m i : ℝ)) =
            (0 : ℝ) * (DiskCovering.N16.Lower.Candidate.simplexSurplus * modeRadius m / 2) := by
        calc
          DiskCovering.N16.Lower.Candidate.simplexSurplus * ((modeCenter m : ℝ) - (modeTail m i : ℝ)) =
              DiskCovering.N16.Lower.Candidate.simplexSurplus *
                ((2 * (modeCenter m : ℝ) - 2 * (modeTail m i : ℝ)) / 2) := by ring
          _ = DiskCovering.N16.Lower.Candidate.simplexSurplus * ((0 : ℝ) / 2) := by rw [h']
          _ = (0 : ℝ) * (DiskCovering.N16.Lower.Candidate.simplexSurplus * modeRadius m / 2) := by ring
      simpa [hp, hn] using hcalc

theorem mode_vertex_bound_scaled (m : ModeIndex) (i : AnchorIndex) :
    |modeVertex m i| ≤ DiskCovering.N16.Lower.Candidate.simplexSurplus * modeRadius m / 2 := by
  exact mode_vertex_bound m i

end

end DiskCovering.N16.Lower.Candidate.QuinticPolarPrelude

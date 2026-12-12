module

public import DiskCovering.N16.Lower.Candidate.QuinticAnalysisInterface
meta import DiskCovering.N16.Lower.Candidate.QuinticAnalysisInterface
public import DiskCovering.N16.Lower.Candidate.QuinticTableError
meta import DiskCovering.N16.Lower.Candidate.QuinticTableError
public import DiskCovering.N16.Lower.Candidate.QuinticRemainder
meta import DiskCovering.N16.Lower.Candidate.QuinticRemainder
public import DiskCovering.N16.Lower.Candidate.QuinticModeApproxIndexed
meta import DiskCovering.N16.Lower.Candidate.QuinticModeApproxIndexed

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N16.Lower.Candidate.QuinticModeRounding

open DiskCovering.N16.Root

noncomputable section

open scoped BigOperators
open DiskCovering.N16.Lower.Candidate.QuinticAnalysisInterface
open DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding
open DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast
open DiskCovering.N16.Lower.Candidate.QuinticData
open DiskCovering.N16.Lower.Candidate.QuinticFourierCompleteBinding
open DiskCovering.N16.Lower.Candidate.QuinticFourierBinding
open DiskCovering.N16.Lower.Candidate.QuinticModeApproxIndexed
open DiskCovering.N16.Lower.Candidate.QuinticModePolar
open DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics
open DiskCovering.N16.Lower.Candidate.QuinticPolarPrelude
open DiskCovering.N16.Lower.Candidate.QuinticRemainder
open DiskCovering.N16.Lower.Candidate.QuinticSemantics
open DiskCovering.N16.Lower.Candidate.QuinticTableError
open DiskCovering.N16.Lower.Candidate.QuinticTableSemantics
open DiskCovering.N16.Lower.Candidate.QuinticTableEnvelope
open Energy.Simplex.QuinticSimplex
open Exact.Interval.RationalTrig

abbrev ModeIndex := Fin 2278

def materializedCoefficientNumerators : Array Int :=
  compiledBody% coefficientNumerators

def materializedFastCoefficient (m : ModeIndex) : ℚ :=
  (materializedCoefficientNumerators[m.val]! : ℚ) /
    (20 * (DiskCovering.N16.Lower.Candidate.IntegerInput.target : ℚ) *
      (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ)^4)

theorem materializedFastCoefficient_eq (m : ModeIndex) :
    materializedFastCoefficient m = fastCoefficient m := by
  rfl

def modeCosTaylorValue (m : ModeIndex) : ℚ :=
  ((modes m).u : ℚ) / modeCoefficientScale +
    materializedFastCoefficient m * (modeParitySign m : ℚ) * cosTaylor (modePhase m)

def modeSinTaylorValue (m : ModeIndex) : ℚ :=
  ((modes m).v : ℚ) / modeCoefficientScale -
    materializedFastCoefficient m * (modeParitySign m : ℚ) * sinTaylor (modePhase m)

def modeCosTaylorResidual (m : ModeIndex) : ℚ := |modeCosTaylorValue m|

def modeSinTaylorResidual (m : ModeIndex) : ℚ := |modeSinTaylorValue m|

def modeCoefficientErrorRat (m : ModeIndex) : ℚ :=
  modeCosTaylorResidual m + modeSinTaylorResidual m +
    |materializedFastCoefficient m| * Exact.Interval.RationalTrig.radianError

def modeCoefficientErrorReal (m : ModeIndex) : ℝ :=
  (modeCoefficientErrorRat m : ℝ)

def tableRoundErrorReal : ℝ :=
  ((tableRoundSlack + (1/10^15 : ℚ) : ℚ) : ℝ)

def modeRoundingDeltaRat (m : ModeIndex) : ℚ :=
  4 * modeCoefficientErrorRat m +
    2 * |materializedFastCoefficient m| * (tableRoundSlack + (1/10^15 : ℚ))

def modeRoundingDelta (m : ModeIndex) : ℝ :=
  (modeRoundingDeltaRat m : ℝ)

private theorem product_approx_bound {u a c p A e t : ℝ}
    (he : |u-a| ≤ e) (hc : |c| ≤ 2) (ha : |a| ≤ A)
    (ht : |c-p| ≤ t) (he0 : 0 ≤ e) (hA : 0 ≤ A) :
    |u*c-a*p| ≤ 2*e + A*t := by
  rw [show u*c-a*p = (u-a)*c + a*(c-p) by ring]
  have hfirst : |u-a| * |c| ≤ e * 2 :=
    mul_le_mul he hc (abs_nonneg _) (by linarith)
  have hsecond : |a| * |c-p| ≤ A * t :=
    mul_le_mul ha ht (abs_nonneg _) hA
  calc
    |(u-a)*c + a*(c-p)| ≤ |(u-a)*c| + |a*(c-p)| := abs_add_le _ _
    _ = |u-a| * |c| + |a| * |c-p| := by rw [abs_mul, abs_mul]
    _ ≤ e * 2 + A * t := add_le_add hfirst hsecond
    _ = 2 * e + A * t := by ring

theorem mode_radius_eq_data (m : ModeIndex) :
    modeRadius m = ((modes m).radius.val : ℝ) := by
  have h := (mode_metadata m).2.2.2.1
  change (modeRadiusNat m : ℝ) = ((modes m).radius.val : ℝ)
  exact_mod_cast h

theorem mode_vertex_radius_lower (m : ModeIndex) :
    (radiusLower (modes m).radius : ℝ) ≤ vertexRadius m := by
  have hr : 0 ≤ ((modes m).radius.val : ℝ) := Nat.cast_nonneg _
  have hs := surplus_bounds.1
  have hhalf : 0 ≤ ((modes m).radius.val : ℝ) / 2 := div_nonneg hr (by norm_num)
  have hmul := mul_le_mul_of_nonneg_right hs hhalf
  have hleft : (radiusLower (modes m).radius : ℝ) =
      (surplusLower : ℝ) * ((modes m).radius.val : ℝ) / 2 := by
    dsimp [radiusLower]
    push_cast
    ring
  rw [hleft]
  dsimp [vertexRadius]
  rw [mode_radius_eq_data]
  calc
    (surplusLower : ℝ) * ((modes m).radius.val : ℝ) / 2 =
        (surplusLower : ℝ) * (((modes m).radius.val : ℝ) / 2) := by ring
    _ ≤ DiskCovering.N16.Lower.Candidate.simplexSurplus * (((modes m).radius.val : ℝ) / 2) := hmul
    _ = DiskCovering.N16.Lower.Candidate.simplexSurplus * ((modes m).radius.val : ℝ) / 2 := by ring

theorem plus_minus_le_five (s : Fin 5 → Int)
    (hs : ∀ i, s i = -1 ∨ s i = 0 ∨ s i = 1) :
    (plusCount s).val + (minusCount s).val ≤ 5 := by
  let p : Nat := ∑ i : Fin 5, if s i = 1 then 1 else 0
  let q : Nat := ∑ i : Fin 5, if s i = -1 then 1 else 0
  have hterm (i : Fin 5) :
      (if s i = 1 then 1 else 0) +
          (if s i = -1 then 1 else 0) ≤ 1 := by
    rcases hs i with h | h | h <;> simp [h]
  have hpq : p + q ≤ 5 := by
    dsimp [p, q]
    calc
      (∑ i : Fin 5, if s i = 1 then 1 else 0) +
          (∑ i : Fin 5, if s i = -1 then 1 else 0) =
          ∑ i : Fin 5,
            ((if s i = 1 then 1 else 0) +
              (if s i = -1 then 1 else 0)) := by
            rw [Finset.sum_add_distrib]
      _ ≤ ∑ _i : Fin 5, 1 :=
        Finset.sum_le_sum (fun i _ => hterm i)
      _ = 5 := by simp
  have hp : p < 6 := by omega
  have hq : q < 6 := by omega
  change (p % 6) + (q % 6) ≤ 5
  rw [Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq]
  exact hpq

theorem mode_amplitude_fast (m : ModeIndex) :
    modeAmplitude m = -(fastCoefficient m : ℝ) *
      (modeParitySign m : ℝ) := by
  unfold modeAmplitude
  rw [← indexed_coefficient_eq_slow m, indexedCoefficient_eq_fast m]

theorem mode_amplitude_materialized (m : ModeIndex) :
    modeAmplitude m = -(materializedFastCoefficient m : ℝ) *
      (modeParitySign m : ℝ) := by
  rw [mode_amplitude_fast, ← materializedFastCoefficient_eq]

private theorem mode_cos_sin_residual_bounds (m : ModeIndex) :
    |((modes m).u : ℝ) / (modeCoefficientScale : ℝ) -
        modeAmplitude m * Real.cos (modePhase m)| ≤ modeCoefficientErrorReal m ∧
    |((modes m).v : ℝ) / (modeCoefficientScale : ℝ) -
        (-modeAmplitude m * Real.sin (modePhase m))| ≤ modeCoefficientErrorReal m := by
  have hsign : |(modeParitySign m : ℝ)| = 1 := by
    dsimp [modeParitySign]
    split <;> norm_num
  have hc := cosRadian_enclosed (modePhase m)
    (by exact_mod_cast mode_phase_range m)
  have hs := sinRadian_enclosed (modePhase m)
    (by exact_mod_cast mode_phase_range m)
  have hcerr : |Real.cos (modePhase m) - (cosTaylor (modePhase m) : ℝ)| ≤
      (Exact.Interval.RationalTrig.radianError : ℝ) := by
    rw [abs_le]
    constructor
    · have h := hc.1
      dsimp [cosRadianBounds] at h
      push_cast at h
      linarith
    · have h := hc.2
      dsimp [cosRadianBounds] at h
      push_cast at h
      linarith
  have hserr : |Real.sin (modePhase m) - (sinTaylor (modePhase m) : ℝ)| ≤
      (Exact.Interval.RationalTrig.radianError : ℝ) := by
    rw [abs_le]
    constructor
    · have h := hs.1
      dsimp [sinRadianBounds] at h
      push_cast at h
      linarith
    · have h := hs.2
      dsimp [sinRadianBounds] at h
      push_cast at h
      linarith
  have hcosResidual :
      |(modeCosTaylorValue m : ℝ)| ≤ (modeCosTaylorResidual m : ℝ) := by
    exact_mod_cast (show |modeCosTaylorValue m| ≤ modeCosTaylorResidual m from le_of_eq rfl)
  have hsinResidual :
      |(modeSinTaylorValue m : ℝ)| ≤ (modeSinTaylorResidual m : ℝ) := by
    exact_mod_cast (show |modeSinTaylorValue m| ≤ modeSinTaylorResidual m from le_of_eq rfl)
  have hcosErr :
      |(materializedFastCoefficient m : ℝ) * (modeParitySign m : ℝ) *
          (Real.cos (modePhase m) - (cosTaylor (modePhase m) : ℝ))| ≤
        |(materializedFastCoefficient m : ℝ)| * (Exact.Interval.RationalTrig.radianError : ℝ) := by
    rw [abs_mul, abs_mul, hsign]
    calc
      |(materializedFastCoefficient m : ℝ)| * 1 *
          |Real.cos (modePhase m) - (cosTaylor (modePhase m) : ℝ)| =
        |(materializedFastCoefficient m : ℝ)| *
          |Real.cos (modePhase m) - (cosTaylor (modePhase m) : ℝ)| := by ring
      _ ≤ |(materializedFastCoefficient m : ℝ)| *
          (Exact.Interval.RationalTrig.radianError : ℝ) :=
        mul_le_mul_of_nonneg_left hcerr (abs_nonneg _)
  have hsinErr :
      |(materializedFastCoefficient m : ℝ) * (modeParitySign m : ℝ) *
          (Real.sin (modePhase m) - (sinTaylor (modePhase m) : ℝ))| ≤
        |(materializedFastCoefficient m : ℝ)| * (Exact.Interval.RationalTrig.radianError : ℝ) := by
    rw [abs_mul, abs_mul, hsign]
    calc
      |(materializedFastCoefficient m : ℝ)| * 1 *
          |Real.sin (modePhase m) - (sinTaylor (modePhase m) : ℝ)| =
        |(materializedFastCoefficient m : ℝ)| *
          |Real.sin (modePhase m) - (sinTaylor (modePhase m) : ℝ)| := by ring
      _ ≤ |(materializedFastCoefficient m : ℝ)| *
          (Exact.Interval.RationalTrig.radianError : ℝ) :=
        mul_le_mul_of_nonneg_left hserr (abs_nonneg _)
  have hcosId :
      ((modes m).u : ℝ) / (modeCoefficientScale : ℝ) +
          (materializedFastCoefficient m : ℝ) * (modeParitySign m : ℝ) * Real.cos (modePhase m) =
        (modeCosTaylorValue m : ℝ) +
          (materializedFastCoefficient m : ℝ) * (modeParitySign m : ℝ) *
            (Real.cos (modePhase m) - (cosTaylor (modePhase m) : ℝ)) := by
    dsimp [modeCosTaylorValue]
    push_cast
    ring
  have hsinId :
      ((modes m).v : ℝ) / (modeCoefficientScale : ℝ) -
          (materializedFastCoefficient m : ℝ) * (modeParitySign m : ℝ) * Real.sin (modePhase m) =
        (modeSinTaylorValue m : ℝ) -
          (materializedFastCoefficient m : ℝ) * (modeParitySign m : ℝ) *
            (Real.sin (modePhase m) - (sinTaylor (modePhase m) : ℝ)) := by
    dsimp [modeSinTaylorValue]
    push_cast
    ring
  have hcosTarget :
      |((modes m).u : ℝ) / (modeCoefficientScale : ℝ) -
          modeAmplitude m * Real.cos (modePhase m)| =
        |((modes m).u : ℝ) / (modeCoefficientScale : ℝ) +
          (materializedFastCoefficient m : ℝ) * (modeParitySign m : ℝ) *
            Real.cos (modePhase m)| := by
    apply congrArg abs
    rw [mode_amplitude_materialized]
    ring
  have hsinTarget :
      |((modes m).v : ℝ) / (modeCoefficientScale : ℝ) -
          (-modeAmplitude m * Real.sin (modePhase m))| =
        |((modes m).v : ℝ) / (modeCoefficientScale : ℝ) -
          (materializedFastCoefficient m : ℝ) * (modeParitySign m : ℝ) *
            Real.sin (modePhase m)| := by
    apply congrArg abs
    rw [mode_amplitude_materialized]
    ring
  constructor
  · rw [hcosTarget, hcosId]
    calc
      |(modeCosTaylorValue m : ℝ) +
          (materializedFastCoefficient m : ℝ) * (modeParitySign m : ℝ) *
            (Real.cos (modePhase m) - (cosTaylor (modePhase m) : ℝ))| ≤
        |(modeCosTaylorValue m : ℝ)| +
        |(materializedFastCoefficient m : ℝ) * (modeParitySign m : ℝ) *
            (Real.cos (modePhase m) - (cosTaylor (modePhase m) : ℝ))| := by
              exact abs_add_le _ _
      _ ≤ (modeCosTaylorResidual m : ℝ) +
          |(materializedFastCoefficient m : ℝ)| *
            (Exact.Interval.RationalTrig.radianError : ℝ) :=
        add_le_add hcosResidual hcosErr
      _ ≤ modeCoefficientErrorReal m := by
        dsimp [modeCoefficientErrorReal, modeCoefficientErrorRat]
        push_cast
        have hnonneg : 0 ≤ (modeSinTaylorResidual m : ℝ) := by
          exact_mod_cast (abs_nonneg (modeSinTaylorValue m))
        have htail : 0 ≤ |(materializedFastCoefficient m : ℝ)| *
            (Exact.Interval.RationalTrig.radianError : ℝ) :=
          mul_nonneg (abs_nonneg _) (by norm_num [Exact.Interval.RationalTrig.radianError])
        have habs : ((|materializedFastCoefficient m| : ℚ) : ℝ) =
            |(materializedFastCoefficient m : ℝ)| := by norm_num
        rw [← habs]
        linarith
  · rw [hsinTarget, hsinId]
    calc
      |(modeSinTaylorValue m : ℝ) -
          (materializedFastCoefficient m : ℝ) * (modeParitySign m : ℝ) *
            (Real.sin (modePhase m) - (sinTaylor (modePhase m) : ℝ))| ≤
        |(modeSinTaylorValue m : ℝ)| +
        |(materializedFastCoefficient m : ℝ) * (modeParitySign m : ℝ) *
            (Real.sin (modePhase m) - (sinTaylor (modePhase m) : ℝ))| := by
              simpa [sub_eq_add_neg, abs_neg] using
                (abs_add_le (modeSinTaylorValue m : ℝ)
                  (-((materializedFastCoefficient m : ℝ) * (modeParitySign m : ℝ) *
                    (Real.sin (modePhase m) - (sinTaylor (modePhase m) : ℝ)))))
      _ ≤ (modeSinTaylorResidual m : ℝ) +
          |(materializedFastCoefficient m : ℝ)| *
            (Exact.Interval.RationalTrig.radianError : ℝ) :=
        add_le_add hsinResidual hsinErr
      _ ≤ modeCoefficientErrorReal m := by
        dsimp [modeCoefficientErrorReal, modeCoefficientErrorRat]
        push_cast
        have hnonneg : 0 ≤ (modeCosTaylorResidual m : ℝ) := by
          exact_mod_cast (abs_nonneg (modeCosTaylorValue m))
        have htail : 0 ≤ |(materializedFastCoefficient m : ℝ)| *
            (Exact.Interval.RationalTrig.radianError : ℝ) :=
          mul_nonneg (abs_nonneg _) (by norm_num [Exact.Interval.RationalTrig.radianError])
        have habs : ((|materializedFastCoefficient m| : ℚ) : ℝ) =
            |(materializedFastCoefficient m : ℝ)| := by norm_num
        rw [← habs]
        linarith

theorem mode_vertex_radius_upper (m : ModeIndex) :
    vertexRadius m ≤
      (surplusUpper : ℝ) * ((modes m).radius.val : ℝ) / 2 := by
  have hs := surplus_bounds.2
  have hrad : 0 ≤ modeRadius m := by
    rw [mode_radius_eq_data]
    positivity
  have hsR : DiskCovering.N16.Lower.Candidate.simplexSurplus ≤ (surplusUpper : ℝ) := hs
  have hrR : 0 ≤ ((modes m).radius.val : ℝ) := Nat.cast_nonneg _
  change DiskCovering.N16.Lower.Candidate.simplexSurplus * modeRadius m / 2 ≤
    (surplusUpper : ℝ) * ((modes m).radius.val : ℝ) / 2
  rw [mode_radius_eq_data]
  have hhalf : 0 ≤ ((modes m).radius.val : ℝ) / 2 :=
    div_nonneg hrR (by norm_num)
  have hmul := mul_le_mul_of_nonneg_right hsR hhalf
  calc
    DiskCovering.N16.Lower.Candidate.simplexSurplus * ((modes m).radius.val : ℝ) / 2 =
        DiskCovering.N16.Lower.Candidate.simplexSurplus * (((modes m).radius.val : ℝ) / 2) := by ring
    _ ≤ (surplusUpper : ℝ) * (((modes m).radius.val : ℝ) / 2) := hmul
    _ = (surplusUpper : ℝ) * ((modes m).radius.val : ℝ) / 2 := by ring

theorem remainder_goal : RemainderGoal := by
  intro m
  have hs0 : 0 ≤ DiskCovering.N16.Lower.Candidate.simplexSurplus := by
    have hq : (0 : ℝ) ≤ (surplusLower : ℝ) := by
      exact_mod_cast surplus_lower_nonneg
    linarith [surplus_bounds.1]
  have hrad0 : 0 ≤ modeRadius m := by
    rw [mode_radius_eq_data]
    positivity
  have hrad : 0 ≤ vertexRadius m := by
    dsimp [vertexRadius]
    exact div_nonneg (mul_nonneg hs0 hrad0) (by norm_num)
  have hupper := mode_vertex_radius_upper m
  have hpow : (vertexRadius m)^6 ≤
      ((surplusUpper : ℝ) * ((modes m).radius.val : ℝ) / 2)^6 := by
    exact pow_le_pow_left₀ hrad hupper 6
  have hnonneg : 0 ≤ (720 : ℝ) := by norm_num
  have hscale : 0 ≤ |(fastCoefficient m : ℝ)| := abs_nonneg _
  have hsign : |(modeParitySign m : ℝ)| = 1 := by
    dsimp [modeParitySign]
    split <;> norm_num
  calc
    |modeAmplitude m| * (vertexRadius m)^6 / 720 =
        |(fastCoefficient m : ℝ)| * (vertexRadius m)^6 / 720 := by
          rw [mode_amplitude_fast]
          rw [abs_mul, abs_neg, hsign]
          ring
    _ ≤ |(fastCoefficient m : ℝ)| *
          (((surplusUpper : ℝ) * ((modes m).radius.val : ℝ) / 2)^6) / 720 := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow hscale) hnonneg
    _ ≤ (modeRemainder m : ℝ) := by
      have hcast : ((surplusUpper * (modes m).radius.val / 2 : ℚ) : ℝ) =
          (surplusUpper : ℝ) * ((modes m).radius.val : ℝ) / 2 := by
        push_cast
        ring
      have hbR : |(fastCoefficient m : ℝ)| *
          (((surplusUpper * (modes m).radius.val / 2 : ℚ) : ℝ)^6) / 720 ≤
          (modeRemainder m : ℝ) := by
        exact_mod_cast (remainder_bound m)
      rw [hcast] at hbR
      exact hbR

theorem mode_rounding_goal : ModeRoundingGoal modeRoundingDelta := by
  intro m i j k l q
  let row : Fin 5 → Fin 12 := ![i, j, k, l, q]
  let b : Fin 4368 := tupleBlock i j k l q
  let p : Fin 6 := plusCount (fun t => modeSign m (row t))
  let qn : Fin 6 := minusCount (fun t => modeSign m (row t))
  let U : ℝ := ((modes m).u : ℝ) /
      (modeCoefficientScale : ℝ)
  let V : ℝ := ((modes m).v : ℝ) /
      (modeCoefficientScale : ℝ)
  let CT : ℝ := ((cosTable (modes m).radius p qn : ℚ) /
      (tableScale : ℚ) : ℝ)
  let ST : ℝ := ((sinTable (modes m).radius p qn : ℚ) /
      (tableScale : ℚ) : ℝ)
  let PC : ℝ := tablePolynomial (modes m).radius p qn 0 (vertexRadius m)
  let PS : ℝ := tablePolynomial (modes m).radius p qn 1 (vertexRadius m)
  let A : ℝ := |(materializedFastCoefficient m : ℝ)|
  let E : ℝ := modeCoefficientErrorReal m
  let T : ℝ := tableRoundErrorReal
  have hp : tableP b (modes m) = p := by
    change tableP (blockOf (rowSymIndex row)) (modes m) =
      plusCount (fun t => modeSign m (row t))
    exact (row_plusCount m row).symm
  have hq : tableQ b (modes m) = qn := by
    change tableQ (blockOf (rowSymIndex row)) (modes m) =
      minusCount (fun t => modeSign m (row t))
    exact (row_minusCount m row).symm
  have hvalid : p.val + qn.val ≤ 5 := by
    exact plus_minus_le_five (fun t => modeSign m (row t)) (fun t => modeSign_cases m (row t))
  have hrlo := mode_vertex_radius_lower m
  have hrhi : vertexRadius m ≤ (radiusUpper (modes m).radius : ℝ) := by
    have hradius : (radiusUpper (modes m).radius : ℝ) =
        (surplusUpper : ℝ) * ((modes m).radius.val : ℝ) / 2 := by
      dsimp [radiusUpper]
      push_cast
      ring
    rw [hradius]
    exact mode_vertex_radius_upper m
  have hCT : |CT - PC| ≤ T := by
    dsimp [CT, PC, T, tableRoundErrorReal]
    exact table_cosine_error (modes m).radius p qn (vertexRadius m)
      hvalid hrlo hrhi
  have hST : |ST - PS| ≤ T := by
    dsimp [ST, PS, T, tableRoundErrorReal]
    exact table_sine_error (modes m).radius p qn (vertexRadius m)
      hvalid hrlo hrhi
  have hCTabs : |CT| ≤ 2 := by
    dsimp [CT]
    exact_mod_cast table_cos_abs (modes m).radius p qn
  have hSTabs : |ST| ≤ 2 := by
    dsimp [ST]
    exact_mod_cast table_sin_abs (modes m).radius p qn
  have hsign : |(modeParitySign m : ℝ)| = 1 := by
    dsimp [modeParitySign]
    split <;> norm_num
  have hA : |modeAmplitude m| = A := by
    rw [mode_amplitude_materialized]
    simp [A, abs_mul, abs_neg, hsign]
  have hAcos : |modeAmplitude m * Real.cos (modePhase m)| ≤ A := by
    rw [abs_mul, hA]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hAsin : |(-modeAmplitude m * Real.sin (modePhase m))| ≤ A := by
    rw [abs_mul, abs_neg, hA]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have happrox := mode_cos_sin_residual_bounds m
  have hU : |U - modeAmplitude m * Real.cos (modePhase m)| ≤ E := by
    simpa [U, E] using happrox.1
  have hV : |V - (-modeAmplitude m * Real.sin (modePhase m))| ≤ E := by
    simpa [V, E] using happrox.2
  have hE0 : 0 ≤ E := by
    dsimp [E, modeCoefficientErrorReal]
    have hrat : 0 ≤ modeCoefficientErrorRat m := by
      dsimp [modeCoefficientErrorRat]
      exact add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_nonneg (abs_nonneg _) (by norm_num [Exact.Interval.RationalTrig.radianError]))
    exact_mod_cast hrat
  have hA0 : 0 ≤ A := abs_nonneg _
  have hrounded : (roundedMode m i j k l q : ℝ) = U * CT + V * ST := by
    change ((modeRounded b m 0 1 2 3 4 : ℚ) : ℝ) = U * CT + V * ST
    rw [modeRounded, hp, hq]
    dsimp [U, V, CT, ST, coefficientScale]
    push_cast
    norm_num [modeCoefficientScale, tableScale]
    ring
  have hpolar := mode_polar5_table m row (modeAmplitude m) (modePhase m)
  have hpolar' : polar5 (modeVertex m)
      (modeAmplitude m * Real.cos (modePhase m))
      (-modeAmplitude m * Real.sin (modePhase m))
      (-modeAmplitude m * Real.cos (modePhase m) / 2)
      (modeAmplitude m * Real.sin (modePhase m) / 6)
      (modeAmplitude m * Real.cos (modePhase m) / 24)
      (-modeAmplitude m * Real.sin (modePhase m) / 120)
      i j k l q =
      modeAmplitude m * Real.cos (modePhase m) * PC -
        modeAmplitude m * Real.sin (modePhase m) * PS := by
    have hpolar0 := hpolar
    change polar5 (modeVertex m)
        (modeAmplitude m * Real.cos (modePhase m))
        (-modeAmplitude m * Real.sin (modePhase m))
        (-modeAmplitude m * Real.cos (modePhase m) / 2)
        (modeAmplitude m * Real.sin (modePhase m) / 6)
        (modeAmplitude m * Real.cos (modePhase m) / 24)
        (-modeAmplitude m * Real.sin (modePhase m) / 120) i j k l q =
      modeAmplitude m * Real.cos (modePhase m) *
          tablePolynomial (modes m).radius (tableP b (modes m))
            (tableQ b (modes m)) 0 (DiskCovering.N16.Lower.Candidate.simplexSurplus * modeRadius m / 2) -
        modeAmplitude m * Real.sin (modePhase m) *
          tablePolynomial (modes m).radius (tableP b (modes m))
            (tableQ b (modes m)) 1 (DiskCovering.N16.Lower.Candidate.simplexSurplus * modeRadius m / 2)
      at hpolar0
    rw [hp, hq] at hpolar0
    simpa [PC, PS, vertexRadius] using hpolar0
  have hcosprod := product_approx_bound hU hCTabs hAcos hCT hE0 hA0
  have hsinprod := product_approx_bound hV hSTabs hAsin hST hE0 hA0
  have hdecomp : U * CT + V * ST -
      (modeAmplitude m * Real.cos (modePhase m) * PC -
        modeAmplitude m * Real.sin (modePhase m) * PS) =
      (U * CT - modeAmplitude m * Real.cos (modePhase m) * PC) +
        (V * ST - (-modeAmplitude m * Real.sin (modePhase m)) * PS) := by
    ring
  have hfinal : |(roundedMode m i j k l q : ℝ) -
      polar5 (fun t => modeVertex m t)
        (modeAmplitude m * Real.cos (modePhase m))
        (-modeAmplitude m * Real.sin (modePhase m))
        (-modeAmplitude m * Real.cos (modePhase m) / 2)
        (modeAmplitude m * Real.sin (modePhase m) / 6)
        (modeAmplitude m * Real.cos (modePhase m) / 24)
        (-modeAmplitude m * Real.sin (modePhase m) / 120)
        i j k l q| ≤ 4 * E + 2 * A * T := by
    rw [hrounded]
    rw [hpolar']
    rw [hdecomp]
    calc
      |(U * CT - modeAmplitude m * Real.cos (modePhase m) * PC) +
          (V * ST - (-modeAmplitude m * Real.sin (modePhase m)) * PS)| ≤
        |U * CT - modeAmplitude m * Real.cos (modePhase m) * PC| +
          |V * ST - (-modeAmplitude m * Real.sin (modePhase m)) * PS| := abs_add_le _ _
      _ ≤ (2*E + A*T) + (2*E + A*T) := add_le_add hcosprod hsinprod
      _ = 4 * E + 2 * A * T := by ring
  have hdelta : modeRoundingDelta m = 4 * E + 2 * A * T := by
    dsimp [modeRoundingDelta, modeRoundingDeltaRat, E, A, T,
      modeCoefficientErrorReal, tableRoundErrorReal]
    push_cast
    ring
  rw [← hdelta] at hfinal
  exact hfinal

def curvatureErrorTotal : ℚ :=
  ∑ m : ModeIndex, modeRoundingDeltaRat m *
    ∑ d : Fin 11, (modeFrequency m d)^2

def curvatureBudgetCheck : Bool :=
  decide ((1/1000000 : ℚ) + (1/10^14 : ℚ) + curvatureErrorTotal ≤ safetyR)

theorem curvatureBudgetCheck_true : curvatureBudgetCheck = true := by
  native_decide

end
end DiskCovering.N16.Lower.Candidate.QuinticModeRounding

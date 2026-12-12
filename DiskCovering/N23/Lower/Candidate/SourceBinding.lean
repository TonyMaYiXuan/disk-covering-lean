module

public import DiskCovering.N23.Lower.Candidate.PhysicalPenalty
public import DiskCovering.N23.Lower.Candidate.VariableTensor
public import DiskCovering.N23.Lower.Candidate.ModalCurvature

@[expose] public section

open DiskCovering.N23.Root.Internal (radius centers)

/-! The 5,670 grouped modes are exactly the frozen response tensors.
This identity includes all 50,850 ordered raw terms and the constant
frequency, before the latter disappears from the Hessian.
-/
namespace DiskCovering.N23.Lower.Candidate.SourceBinding
open scoped BigOperators
open DiskCovering.N23.Lower.Candidate.Modal Energy.Analytic.CosinePolynomial Energy.Harmonic.HarmonicFourier
noncomputable section

def rawCoefficientQ (m : Raw) : ℚ := (rawNumerator m : ℚ)/DiskCovering.N23.Lower.Candidate.ModalInput.modeDenominator
def groupedCoefficientQ (c : Cert) (m : AllMode) : ℚ :=
  (allNumerator c m : ℚ)/DiskCovering.N23.Lower.Candidate.ModalInput.modeDenominator

theorem denominator_binding : DiskCovering.N23.Lower.Candidate.ModalInput.modeDenominator =
    10000*DiskCovering.N23.Lower.Candidate.Input.denominator^4*(DiskCovering.N23.Lower.Candidate.ModalInput.approximateSquaredRadiusNumerator : ℚ) := by
  norm_num [DiskCovering.N23.Lower.Candidate.ModalInput.modeDenominator,DiskCovering.N23.Lower.Candidate.Input.denominator,DiskCovering.N23.Lower.Candidate.ModalInput.approximateSquaredRadiusNumerator]

theorem raw_coefficient_binding (m : Raw) :
    DiskCovering.N23.Lower.Candidate.VariableTensor.frozenCoefficient m = (rawCoefficientQ m : ℝ) := by
  have hq : (DiskCovering.N23.Lower.Candidate.Input.denominator : ℝ) ≠ 0 := by norm_num [DiskCovering.N23.Lower.Candidate.Input.denominator]
  have hs : (DiskCovering.N23.Lower.Candidate.ModalInput.approximateSquaredRadiusNumerator : ℝ) ≠ 0 := by
    norm_num [DiskCovering.N23.Lower.Candidate.ModalInput.approximateSquaredRadiusNumerator]
  have hq60 : (1152921504606846976 : ℝ) = (DiskCovering.N23.Lower.Candidate.Input.denominator : ℝ) := by
    norm_num [DiskCovering.N23.Lower.Candidate.Input.denominator]
  rcases m with p | p
  · simp only [DiskCovering.N23.Lower.Candidate.VariableTensor.frozenCoefficient,DiskCovering.N23.Lower.Candidate.VariableTensor.approximateCoefficient,
      Sum.elim_inl,DiskCovering.N23.Lower.Candidate.VariableTensor.quadraticMoment,Energy.Harmonic.HarmonicTensorBounds.weighted,
      Pi.smul_apply,smul_eq_mul,Energy.Harmonic.HarmonicTensorBounds.quadratic,Energy.Harmonic.HarmonicTensorBounds.tensor,
      DiskCovering.N23.Lower.Candidate.PhysicalPenalty.approximateDifference_binding,rawCoefficientQ,rawNumerator,
      denominator_binding,Rat.cast_sum,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,
      Rat.cast_intCast,Int.cast_sum,Int.cast_mul,Int.cast_sub,Int.cast_ofNat,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e _
    dsimp [DiskCovering.N23.Lower.Candidate.RootResponse.approximateWeight,DiskCovering.N23.Lower.Candidate.Input.weight,DiskCovering.N23.Lower.Candidate.Input.penalty,
      DiskCovering.N23.Lower.Candidate.PhysicalPenalty.approximateDifferenceQ]
    push_cast
    rw [hq60]
    field_simp [hq,hs]
  · simp only [DiskCovering.N23.Lower.Candidate.VariableTensor.frozenCoefficient,DiskCovering.N23.Lower.Candidate.VariableTensor.approximateCoefficient,
      Sum.elim_inr,DiskCovering.N23.Lower.Candidate.VariableTensor.quarticMoment,Energy.Harmonic.HarmonicTensorBounds.weighted,
      Pi.smul_apply,smul_eq_mul,Energy.Harmonic.HarmonicTensorBounds.quartic,Energy.Harmonic.HarmonicTensorBounds.quadratic,
      Energy.Harmonic.HarmonicTensorBounds.tensor,DiskCovering.N23.Lower.Candidate.PhysicalPenalty.approximateDifference_binding,
      rawCoefficientQ,rawNumerator,denominator_binding,Rat.cast_sum,Rat.cast_div,Rat.cast_mul,
      Rat.cast_pow,Rat.cast_ofNat,Rat.cast_intCast,Int.cast_sum,Int.cast_mul,
      Finset.sum_div,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    dsimp [DiskCovering.N23.Lower.Candidate.RootResponse.approximateWeight,DiskCovering.N23.Lower.Candidate.Input.weight,DiskCovering.N23.Lower.Candidate.Input.penalty,
      DiskCovering.N23.Lower.Candidate.PhysicalPenalty.approximateDifferenceQ,DiskCovering.N23.Lower.Candidate.RootResponse.squaredRadiusProposal]
    push_cast
    field_simp [hq,hs]

theorem grouped_coefficients (c : Cert) (hc : sourceCheck c = true) (m : AllMode) :
    groupedCoefficientQ c m = ∑ r : Raw, if tag c r = m then rawCoefficientQ r else 0 := by
  rw [groupedCoefficientQ,source_coefficients c hc m]
  simp only [Int.cast_sum,Finset.sum_div,rawCoefficientQ]
  apply Finset.sum_congr rfl
  intro r _
  split_ifs <;> simp

/-- Opposite Fourier modes have the same Hessian term as well as the
same value; squaring the directional phase cancels the sign. -/
theorem second_grouped {I M T : Type*} [Fintype I] [Fintype M] [Fintype T] [DecidableEq M]
    (a : M → I → ℤ) (raw : T → I → ℤ) (index : T → M)
    (c : M → ℚ) (d : T → ℚ)
    (hcoeff : ∀ m, c m = ∑ t, if index t = m then d t else 0)
    (hfreq : ∀ t, raw t = a (index t) ∨ raw t = -a (index t))
    (θ h : I → ℝ) :
    second (fun m i => (a m i : ℝ)) (fun m => (c m : ℝ)) θ h =
      second (fun t i => (raw t i : ℝ)) (fun t => (d t : ℝ)) θ h := by
  unfold second
  simp_rw [hcoeff,Rat.cast_sum]
  simp_rw [← Finset.sum_neg_distrib,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  have hterm : Real.cos (phase (fun i => (raw t i : ℝ)) θ)*
      (phase (fun i => (raw t i : ℝ)) h)^2 =
      Real.cos (phase (fun i => (a (index t) i : ℝ)) θ)*
        (phase (fun i => (a (index t) i : ℝ)) h)^2 := by
    rcases hfreq t with hp | hn
    · rw [hp]
    · simp [hn,phase,Finset.sum_neg_distrib]
  simp only [mul_assoc]
  rw [hterm]
  simp [apply_ite,ite_mul]

def rawDirection (m : Raw) (i : Direction) : ℝ := rawFrequencyReal m i.succ

theorem grouped_second (c : Cert) (hc : sourceCheck c = true) (θ h : Direction → ℝ) :
    second rawDirection DiskCovering.N23.Lower.Candidate.VariableTensor.frozenCoefficient θ h =
      second (DiskCovering.N23.Lower.Candidate.ModalCurvature.frequencyR c) (DiskCovering.N23.Lower.Candidate.ModalCurvature.coefficient c) θ h := by
  have hfreq (r : Raw) : (fun i : Direction => rawFrequency r i.succ) =
      (fun i : Direction => allFrequency c (tag c r) i.succ) ∨
      (fun i : Direction => rawFrequency r i.succ) =
        -(fun i : Direction => allFrequency c (tag c r) i.succ) := by
    rcases source_frequencies c hc r with hp | hn
    · left; funext i; exact congrFun hp i.succ
    · right; funext i; exact congrFun hn i.succ
  have hs := second_grouped (fun (m : AllMode) (i : Direction) => allFrequency c m i.succ)
    (fun (r : Raw) (i : Direction) => rawFrequency r i.succ) (tag c)
    (groupedCoefficientQ c) rawCoefficientQ (grouped_coefficients c hc) hfreq θ h
  have hraw : second rawDirection DiskCovering.N23.Lower.Candidate.VariableTensor.frozenCoefficient θ h =
      second (fun (r : Raw) (i : Direction) => (rawFrequency r i.succ : ℝ))
        (fun r => (rawCoefficientQ r : ℝ)) θ h := by
    rw [show DiskCovering.N23.Lower.Candidate.VariableTensor.frozenCoefficient=(fun r => (rawCoefficientQ r : ℝ)) from
      funext raw_coefficient_binding]
    rfl
  rw [hraw,← hs]
  unfold second
  rw [Fin.sum_univ_castSucc]
  have hterm (m : Mode) :
      -(groupedCoefficientQ c m.castSucc : ℝ)*
        Real.cos (phase (fun i : Direction => (allFrequency c m.castSucc i.succ : ℝ)) θ)*
          (phase (fun i : Direction => (allFrequency c m.castSucc i.succ : ℝ)) h)^2 =
      -DiskCovering.N23.Lower.Candidate.ModalCurvature.coefficient c m*Real.cos (phase (DiskCovering.N23.Lower.Candidate.ModalCurvature.frequencyR c m) θ)*
        (phase (DiskCovering.N23.Lower.Candidate.ModalCurvature.frequencyR c m) h)^2 := by
    simp [groupedCoefficientQ,allNumerator,allFrequency,m.isLt,fullFrequency,
      DiskCovering.N23.Lower.Candidate.ModalCurvature.coefficient,DiskCovering.N23.Lower.Candidate.ModalScalar.sourceCoefficient]
    rfl
  simp_rw [hterm]
  simp [allFrequency,phase]

theorem reduced_second_error (θ h : Direction → ℝ) :
    |second rawDirection DiskCovering.N23.Lower.Candidate.VariableTensor.rootCoefficient θ h-
      second rawDirection DiskCovering.N23.Lower.Candidate.VariableTensor.frozenCoefficient θ h| ≤
        (320000*(DiskCovering.N23.Lower.Candidate.RootResponse.error : ℝ))*(∑ i, h i^2) := by
  let liftedθ : Angle → ℝ := Fin.cases 0 θ
  let liftedH : Angle → ℝ := Fin.cases 0 h
  have he := DiskCovering.N23.Lower.Candidate.VariableFourier.second_error DiskCovering.N23.Lower.Candidate.VariableTensor.rootCoefficient
    DiskCovering.N23.Lower.Candidate.VariableTensor.frozenCoefficient liftedθ liftedH
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left DiskCovering.N23.Lower.Candidate.VariableTensor.root_coefficient_error (by norm_num : (0 : ℝ) ≤ 16))
    (Finset.sum_nonneg (s:=Finset.univ) (fun i _ => sq_nonneg (liftedH i)))
  have hphase (m : Raw) (x : Direction → ℝ) :
      phase (rawFrequencyReal m) (Fin.cases 0 x) = phase (rawDirection m) x := by
    simp [phase,rawDirection,Fin.sum_univ_succ]
  have hv : (∑ i, liftedH i^2) = ∑ i, h i^2 := by
    rw [Fin.sum_univ_succ]
    simp only [liftedH,Fin.cases_zero,Fin.cases_succ,zero_pow (by decide : 2 ≠ 0),zero_add]
  rw [hv] at he hm
  simp only [liftedθ,liftedH,second,hphase] at he
  unfold second
  linarith only [he,hm]

end
end DiskCovering.N23.Lower.Candidate.SourceBinding

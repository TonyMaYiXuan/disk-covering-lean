module

public import DiskCovering.N15.Lower.Candidate.StressData
meta import DiskCovering.N15.Lower.Candidate.StressData

@[expose] public section

namespace DiskCovering.N15.Lower.Candidate

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rootMidpointQ (i : Fin 148) : ℚ :=
  (Root.centerNumerators.getD i.val 0 : ℚ)/(Root.centerDenominator : ℚ)

def roundedBindingCheck (c : StressCertificate) : Bool :=
  (List.finRange 148).all (fun i => decide (
    ((c.value i.val-2 : Int) : ℚ) ≤
        (stressScale : ℚ)*(rootMidpointQ i-1/(10 : ℚ)^80) ∧
      (stressScale : ℚ)*(rootMidpointQ i+1/(10 : ℚ)^80) ≤
        ((c.value i.val+2 : Int) : ℚ)))

theorem roundedBinding_sound {c : StressCertificate}
    (hc : roundedBindingCheck c = true) (z : Root.Vector)
    (hz : Root.tightBox.Contains z) : c.Contains z := by
  intro i
  have h := of_decide_eq_true
    (List.all_eq_true.mp hc i (by simp))
  have hlo : ((c.value i.val-2 : Int) : ℝ) ≤
      (stressScale : ℝ)*(Root.midpoint i-1/(10 : ℝ)^80) := by
    have hh := (Rat.cast_le (K := ℝ)).mpr h.1
    simpa only [rootMidpointQ,Root.midpoint,Rat.cast_mul,Rat.cast_sub,
      Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat,
      Rat.cast_intCast,Rat.cast_natCast] using hh
  have hhi : (stressScale : ℝ)*(Root.midpoint i+1/(10 : ℝ)^80) ≤
      ((c.value i.val+2 : Int) : ℝ) := by
    have hh := (Rat.cast_le (K := ℝ)).mpr h.2
    simpa only [rootMidpointQ,Root.midpoint,Rat.cast_mul,Rat.cast_add,
      Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat,
      Rat.cast_intCast,Rat.cast_natCast] using hh
  have hb := hz i
  have hl := mul_le_mul_of_nonneg_left hb.1
    (by norm_num [stressScale] : (0 : ℝ) ≤ stressScale)
  have hu := mul_le_mul_of_nonneg_left hb.2
    (by norm_num [stressScale] : (0 : ℝ) ≤ stressScale)
  change (c.input i.val).Contains ((stressScale : ℝ)*z i)
  simp only [StressCertificate.input,i.isLt,ite_eq_left,IntInterval.Contains]
  exact ⟨hlo.trans hl,hu.trans hhi⟩

def actualStressCheck : Bool :=
  parsedStress.isSome && roundedBindingCheck actualStress && stressCheck actualStress

theorem actual_stress_check : actualStressCheck = true := by
  native_decide

theorem actualStress_contains_root (z : Root.Vector) (hz : Root.RootSpec z) :
    actualStress.Contains z := by
  have h := actual_stress_check
  simp only [actualStressCheck,Bool.and_eq_true_iff] at h
  exact roundedBinding_sound h.1.2 z hz.2

/-- Actual root-box coercivity, independently of a chosen root witness.
Both the root-box-to-Q15 inclusion and the entire interval congruence are
finite checks of the literal input. -/
theorem actual_stress_positive (z : Root.Vector) (hz : Root.RootSpec z)
    (d : Fin 76 → ℝ) (hd : d ≠ 0) :
    0 < Exact.Matrix.FiniteQuadraticForm.quad (stressMatrix z) d := by
  have h := actual_stress_check
  simp only [actualStressCheck,Bool.and_eq_true_iff] at h
  exact stressCheck_sound h.2 (actualStress_contains_root z hz) d hd

end DiskCovering.N15.Lower.Candidate

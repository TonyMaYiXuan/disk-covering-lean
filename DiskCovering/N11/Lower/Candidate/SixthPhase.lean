module

public import DiskCovering.N11.Lower.Candidate.SixthSchema

@[expose] public section

/-!
Finite tail identities imply the actual affine phase on the entire closed
ordered-angle domain. The 23 radian boxes are checked by the existing
25-term RationalTrig API. No midpoint, extrema-search or rounding-program
semantic theorem is needed.
-/

namespace DiskCovering.N11.Lower.Candidate.CandidateSixthPhase11

open scoped BigOperators
open DiskCovering.N11.Lower.Candidate.CandidateSemantics11 DiskCovering.N11.Lower.Candidate.CandidateSixthSchema11
open Exact.Interval
noncomputable section

def center (cert : Certificate) (m : Mode) : ℝ :=
  (residue cert m : ℝ)+(centerTwice cert m : ℝ)*Real.pi

def radius (cert : Certificate) (m : Mode) : ℝ :=
  ((cert.radiusClass.get m).val : ℝ)*surplus/2

def vertex (cert : Certificate) (m : Mode) (i : Anchor) : ℝ :=
  radius cert m*(code cert m i : ℝ)

theorem phase_facts (cert : Certificate) (hc : checkPhase cert = true) (m : Mode) :
    (∑ i : Anchor, frequency cert m i) = 0 ∧
    residue cert m = cert.radianArgument.get (cert.trigRef.get m) ∧
    0 ≤ (radiusBounds cert m).lo ∧
    ∀ i : Anchor, |code cert m i| ≤ 1 ∧
      ((cert.radiusClass.get m).val : ℚ)*code cert m i =
        (centerTwice cert m : ℚ)-2*(DiskCovering.N11.Lower.Candidate.CandidateSixthSchema11.tail cert m i : ℚ) := by
  unfold checkPhase at hc
  exact (of_decide_eq_true hc) m

theorem radius_nonneg (cert : Certificate) (m : Mode) : 0 ≤ radius cert m := by
  unfold radius
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) surplus_pos.le) (by norm_num)

theorem tail_cast (cert : Certificate) (m : Mode) (i : Anchor) :
    (DiskCovering.N11.Lower.Candidate.CandidateSixthSchema11.tail cert m i : ℝ) =
      DiskCovering.N11.Lower.Candidate.CandidateSemantics11.tail (fun j => (frequency cert m j : ℝ)) i := by
  simp [DiskCovering.N11.Lower.Candidate.CandidateSixthSchema11.tail, DiskCovering.N11.Lower.Candidate.CandidateSemantics11.tail, Int.cast_sum, apply_ite]

theorem vertex_tail (cert : Certificate) (hc : checkPhase cert = true)
    (m : Mode) (i : Anchor) :
    vertex cert m i = surplus*((centerTwice cert m : ℝ)/2-
      DiskCovering.N11.Lower.Candidate.CandidateSemantics11.tail (fun j => (frequency cert m j : ℝ)) i) := by
  have hq := ((phase_facts cert hc m).2.2.2 i).2
  have he : ((cert.radiusClass.get m).val : ℝ)*(code cert m i : ℝ) =
      (centerTwice cert m : ℝ)-2*(DiskCovering.N11.Lower.Candidate.CandidateSixthSchema11.tail cert m i : ℝ) := by
    exact_mod_cast hq
  rw [← tail_cast]
  calc
    vertex cert m i = (surplus/2)*
        (((cert.radiusClass.get m).val : ℝ)*(code cert m i : ℝ)) := by
          unfold vertex radius
          ring
    _ = _ := by rw [he]; ring

theorem center_identity (cert : Certificate) (m : Mode) :
    center cert m = (DiskCovering.N11.Lower.Candidate.CandidateInput.gapCap : ℝ)*
        (∑ j : Anchor, (frequency cert m j : ℝ)*(j.val : ℝ))-
      surplus*((centerTwice cert m : ℝ)/2) := by
  unfold center residue surplus
  push_cast
  ring

theorem phase_identity (cert : Certificate) (hc : checkPhase cert = true)
    (m : Mode) (θ : Angle) (hθ : OrderedDomain θ) :
    Energy.Analytic.CosinePolynomial.phase (fun i => (frequency cert m i : ℝ)) θ =
      center cert m+∑ i, simplexCoordinates θ i*vertex cert m i := by
  rw [center_identity]
  simp_rw [vertex_tail cert hc m]
  exact centered_phase_from_simplex (fun i => (frequency cert m i : ℝ)) θ hθ
    ((centerTwice cert m : ℝ)/2)

theorem vertex_abs_le (cert : Certificate) (hc : checkPhase cert = true)
    (m : Mode) (i : Anchor) : |vertex cert m i| ≤ radius cert m := by
  have hq := ((phase_facts cert hc m).2.2.2 i).1
  have hi : |(code cert m i : ℝ)| ≤ 1 := by exact_mod_cast hq
  unfold vertex
  rw [abs_mul, abs_of_nonneg (radius_nonneg cert m)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hi (radius_nonneg cert m)

theorem pi_enclosed : (piLower : ℝ) ≤ Real.pi ∧ Real.pi ≤ (piUpper : ℝ) := by
  constructor
  · rw [show (piLower : ℝ) = 3.14159265358979323846 by norm_num [piLower]]
    exact le_of_lt Real.pi_gt_d20
  · rw [show (piUpper : ℝ) = 3.14159265358979323847 by norm_num [piUpper]]
    exact le_of_lt Real.pi_lt_d20

theorem radiusBounds_contains (cert : Certificate) (m : Mode) :
    Contains (radiusBounds cert m) (radius cert m) := by
  have hlo := pi_enclosed.1
  have hhi := pi_enclosed.2
  have hr : (0 : ℝ) ≤ (cert.radiusClass.get m).val := Nat.cast_nonneg _
  unfold Contains radiusBounds radius surplus
  push_cast
  constructor
  · nlinarith [mul_nonneg hr (sub_nonneg.mpr hhi)]
  · nlinarith [mul_nonneg hr (sub_nonneg.mpr hlo)]

theorem center_as_shift (cert : Certificate) (m : Mode) :
    center cert m = (residue cert m : ℝ)-
      ((cert.centerShift.get m).val : ℝ)*Real.pi := by
  unfold center centerTwice
  push_cast
  ring

theorem cosine_shift (k : Fin 3) (x : ℝ) :
    Real.cos (x-(k.val : ℝ)*Real.pi) =
      ((if k.val = 1 then (-1 : ℚ) else 1) : ℝ)*Real.cos x := by
  fin_cases k <;> norm_num [Real.cos_sub_pi, Real.cos_sub_two_pi]

theorem sine_shift (k : Fin 3) (x : ℝ) :
    Real.sin (x-(k.val : ℝ)*Real.pi) =
      ((if k.val = 1 then (-1 : ℚ) else 1) : ℝ)*Real.sin x := by
  fin_cases k <;> norm_num [Real.sin_sub_pi, Real.sin_sub_two_pi]

theorem cosineBounds_contains (cert : Certificate)
    (ht : checkTrig cert = true) (hp : checkPhase cert = true) (m : Mode) :
    Contains (cosineBounds cert m) (Real.cos (center cert m)) := by
  unfold checkTrig at ht
  have ht' := (of_decide_eq_true ht) (cert.trigRef.get m)
  have hb := Exact.Interval.RationalTrig.cosRadianBounds_sound _ _ _ ht'.1
  have hs := scaleBounds_contains hb (paritySign cert m)
  have hr := (phase_facts cert hp m).2.1
  have hrad : (residue cert m : ℝ) =
      (cert.radianArgument.get (cert.trigRef.get m) : ℚ) := by exact_mod_cast hr
  have hvalue : Real.cos (cert.radianArgument.get (cert.trigRef.get m) : ℝ) *
      (paritySign cert m : ℝ) =
        Real.cos (center cert m) := by
    rw [center_as_shift, hrad, cosine_shift]
    by_cases hshift : (cert.centerShift.get m).val = 1 <;>
      simp [paritySign, hshift, mul_comm]
  change Contains (scaleBounds (cert.cosineRadian.get (cert.trigRef.get m))
    (paritySign cert m)) (Real.cos (center cert m))
  rw [← hvalue]
  exact hs

theorem sineBounds_contains (cert : Certificate)
    (ht : checkTrig cert = true) (hp : checkPhase cert = true) (m : Mode) :
    Contains (sineBounds cert m) (Real.sin (center cert m)) := by
  unfold checkTrig at ht
  have ht' := (of_decide_eq_true ht) (cert.trigRef.get m)
  have hb := Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ ht'.2
  have hs := scaleBounds_contains hb (paritySign cert m)
  have hr := (phase_facts cert hp m).2.1
  have hrad : (residue cert m : ℝ) =
      (cert.radianArgument.get (cert.trigRef.get m) : ℚ) := by exact_mod_cast hr
  have hvalue : Real.sin (cert.radianArgument.get (cert.trigRef.get m) : ℝ) *
      (paritySign cert m : ℝ) =
        Real.sin (center cert m) := by
    rw [center_as_shift, hrad, sine_shift]
    by_cases hshift : (cert.centerShift.get m).val = 1 <;>
      simp [paritySign, hshift, mul_comm]
  change Contains (scaleBounds (cert.sineRadian.get (cert.trigRef.get m))
    (paritySign cert m)) (Real.sin (center cert m))
  rw [← hvalue]
  exact hs


end
end DiskCovering.N11.Lower.Candidate.CandidateSixthPhase11

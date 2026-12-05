module

public import DiskCovering.N27.Lower.Classification.OneDeepCircles

@[expose] public section

/-! Exact endpoint-envelope monotonicity in the witness radial lower bound.
This justifies using the same owner cell's lower endpoint in the finite
price checker, while the owner-circle charges retain the full owner cell. -/
namespace DiskCovering.N27.Classification.OneDeepTail
noncomputable section

theorem circleHalfCapacity_le_radial_arcsin {v t : ℝ}
    (hv : 0 < v) (ht : upperRadius < t) :
    circleHalfCapacity v t ≤ Real.arcsin (upperRadius / t) := by
  have ht0 := upperRadius_pos.trans ht
  let q := Real.sqrt (t ^ 2 - upperRadius ^ 2)
  have hrad : 0 < t ^ 2 - upperRadius ^ 2 := by nlinarith [upperRadius_pos]
  have hq : 0 < q := Real.sqrt_pos.mpr hrad
  have hqSq : q ^ 2 = t ^ 2 - upperRadius ^ 2 := Real.sq_sqrt hrad.le
  have hmin : circleCos t q ≤ circleCos t v := by
    have he : circleCos t q = q / t := by
      unfold circleCos
      field_simp [ht0.ne', hq.ne']
      nlinarith only [hqSq]
    rw [he]
    unfold circleCos
    apply (le_div_iff₀ (by positivity : 0 < 2 * t * v)).2
    have he' : q / t * (2 * t * v) = 2 * q * v := by
      field_simp [ht0.ne']
    rw [he']
    nlinarith only [hqSq, sq_nonneg (v - q)]
  have h := Real.antitone_arccos hmin
  change circleHalfCapacity t v ≤ circleHalfCapacity t q at h
  rw [circleHalfCapacity_symm t v, circleHalfCapacity_symm t q] at h
  exact h.trans_eq (endpoint_junction hq ht0 (by linarith only [hqSq]))

theorem endpointCapacity_antitone_lower {a b t : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (ht : upperRadius < t) :
    endpointCapacity b t ≤ endpointCapacity a t := by
  have hb := ha.trans_le hab
  by_cases hA : a ^ 2 ≤ t ^ 2 - upperRadius ^ 2
  · simp only [endpointCapacity, ite_eq_left hA]
    by_cases hB : b ^ 2 ≤ t ^ 2 - upperRadius ^ 2
    · simp only [ite_eq_left hB, le_refl]
    · simp only [ite_eq_right hB]
      exact circleHalfCapacity_le_radial_arcsin hb ht
  · have hB : ¬ b ^ 2 ≤ t ^ 2 - upperRadius ^ 2 := by
      have hsq : a ^ 2 ≤ b ^ 2 := by nlinarith
      exact fun hb' => hA (hsq.trans hb')
    simp only [endpointCapacity, ite_eq_right hA, ite_eq_right hB]
    rw [circleHalfCapacity_symm b t, circleHalfCapacity_symm a t]
    exact circleHalfCapacity_antitone (upperRadius_pos.trans ht) ha hab (le_of_not_ge hA)

end
end DiskCovering.N27.Classification.OneDeepTail

namespace DiskCovering.N27.Classification.OneDeepMass
open OneDeepTail
noncomputable section

def endpoint (ownerRadius shellRadius : ℝ) : ℝ :=
  if (ownerRadius - 1) ^ 2 ≤ shellRadius ^ 2 - 1 then Real.arcsin (1 / shellRadius)
  else beta (ownerRadius - 1) shellRadius

theorem endpoint_scale (o t : ℝ) :
    endpoint o t = endpointCapacity (upperRadius * (o - 1)) (upperRadius * t) := by
  have hcondition : (upperRadius * (o - 1)) ^ 2 ≤ (upperRadius * t) ^ 2 - upperRadius ^ 2 ↔
      (o - 1) ^ 2 ≤ t ^ 2 - 1 := by
    rw [mul_pow, show (upperRadius * t) ^ 2 - upperRadius ^ 2 =
      upperRadius ^ 2 * (t ^ 2 - 1) by ring]
    constructor
    · intro h
      by_contra hlt
      exact absurd h (not_le_of_gt (mul_lt_mul_of_pos_left (lt_of_not_ge hlt)
        (sq_pos_of_pos upperRadius_pos)))
    · intro h
      exact mul_le_mul_of_nonneg_left h (sq_nonneg upperRadius)
  unfold endpoint endpointCapacity
  simp only [hcondition]
  split_ifs
  · congr 1
    by_cases ht : t = 0
    · simp [ht]
    · field_simp [upperRadius_pos.ne', ht]
  · have h := beta_scale (o - 1) (upperRadius * t)
    simpa [upperRadius_pos.ne'] using h

theorem endpoint_antitone_owner {a b t : ℝ} (ha : 1 < a) (hab : a ≤ b) (ht : 1 < t) :
    endpoint b t ≤ endpoint a t := by
  rw [endpoint_scale, endpoint_scale]
  apply endpointCapacity_antitone_lower
  · exact mul_pos upperRadius_pos (sub_pos.mpr ha)
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_right hab 1) upperRadius_pos.le
  · nlinarith [upperRadius_pos]

end
end DiskCovering.N27.Classification.OneDeepMass

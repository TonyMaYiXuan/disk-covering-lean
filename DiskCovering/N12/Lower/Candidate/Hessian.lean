module

public import DiskCovering.N12.Lower.Candidate.ActualData
meta import DiskCovering.N12.Lower.Candidate.ActualData

@[expose] public section
/-! Actual-input whole-angle Hessian bound. This file binds the rational
interval replay to the original real 36-edge stress, and binds the checked
9-gap Gram form to the actual second derivatives of its reduced energy. -/

namespace DiskCovering.N12.Lower.Candidate
open Root (Params RootBox kktBounds)
open Energy.Graph (edgeNetwork)
open scoped BigOperators
open Energy.Analytic.CosinePolynomial

theorem realKron_contains (x : Params) (hx : RootBox x) :
    ∀ i j, Exact.Interval.Contains (intervalState18 i j) (realKron x i j) := by
  have hsource := edgeBounds_contains stressEdges
    (fun e => kktBounds (stressWeightIndex e)) (stressWeight x)
    (fun e => hx (stressWeightIndex e))
  have hinit : ∀ i j, Exact.Interval.Contains (intervalState0 i j)
      (Energy.Graph.edgeNetwork stressEdges (stressWeight x) i j) :=
    fun i j => Exact.Interval.subset (initialInterval_checked i j) (hsource i j)
  have h := intervalChainCheck_sound intervalState0 intervalChain
    (Energy.Graph.edgeNetwork stressEdges (stressWeight x)) intervalChain_checked hinit
  simpa only [intervalChain_pivots, finalBounds_eq, realKron] using h

def shortFrequency (e : Fin 36) (k : Fin 9) : ℚ :=
  if (pairIndices e).2.val-(pairIndices e).1.val ≤ 4 then frequency e k
  else 1-frequency e k

theorem shortFrequency_nonneg : ∀ e k, 0 ≤ shortFrequency e k := by native_decide

theorem shortFrequency_sum : ∀ e,
    (∑ k, shortFrequency e k) = ((shortDistance e).val+1 : ℚ) := by native_decide

noncomputable def shortArc (e : Fin 36) (g : Fin 9 → ℝ) : ℝ :=
  if (pairIndices e).2.val-(pairIndices e).1.val ≤ 4 then
    phase (fun k => (frequency e k : ℝ)) g
  else 2*Real.pi-phase (fun k => (frequency e k : ℝ)) g

theorem shortArc_eq_sum (e : Fin 36) (g : Fin 9 → ℝ)
    (hsum : ∑ k, g k = 2*Real.pi) :
    shortArc e g = ∑ k, (shortFrequency e k : ℝ)*g k := by
  by_cases h : (pairIndices e).2.val-(pairIndices e).1.val ≤ 4
  · simp only [shortArc,shortFrequency,ite_eq_left h,phase]
  · simp only [shortArc,shortFrequency,ite_eq_right h,Rat.cast_sub,Rat.cast_one,
      sub_mul,one_mul,Finset.sum_sub_distrib,hsum,phase]

theorem shortArc_bounds (e : Fin 36) (g : Fin 9 → ℝ) (hg : Admissible g) :
    0 ≤ shortArc e g ∧
      shortArc e g ≤ ((shortDistance e).val+1 : ℝ)*(delta : ℝ) := by
  rw [shortArc_eq_sum e g hg.2]
  have hn (k : Fin 9) : (0 : ℝ) ≤ shortFrequency e k := by
    exact_mod_cast shortFrequency_nonneg e k
  constructor
  · exact Finset.sum_nonneg (fun k _ => mul_nonneg (hn k) (hg.1 k).1)
  · calc
      _ ≤ ∑ k, (shortFrequency e k : ℝ)*(delta : ℝ) :=
        Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hg.1 k).2 (hn k))
      _ = ((shortDistance e).val+1 : ℝ)*(delta : ℝ) := by
        rw [← Finset.sum_mul]
        have h : (∑ k, (shortFrequency e k : ℝ)) = ((shortDistance e).val+1 : ℝ) := by
          exact_mod_cast shortFrequency_sum e
        rw [h]

theorem phase_cos_eq_shortArc (e : Fin 36) (g : Fin 9 → ℝ) :
    Real.cos (phase (fun k => (frequency e k : ℝ)) g) = Real.cos (shortArc e g) := by
  by_cases h : (pairIndices e).2.val-(pairIndices e).1.val ≤ 4
  · simp only [shortArc,ite_eq_left h]
  · simp only [shortArc,ite_eq_right h,Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi]
    ring

theorem actual_cosine_lower (e : Fin 36) (g : Fin 9 → ℝ) (hg : Admissible g) :
    (cosLower (shortDistance e) : ℝ) ≤
      Real.cos (phase (fun k => (frequency e k : ℝ)) g) := by
  have ht := (Exact.Interval.RationalTrig.cosRadianBounds_sound
    (((shortDistance e).val+1)*delta) (cosLower (shortDistance e)) 1
    (cosLower_checked (shortDistance e))).1
  have harc := shortArc_bounds e g hg
  have hsmall : (((shortDistance e).val+1 : ℝ)*(delta : ℝ)) ≤ Real.pi := by
    have hd : (shortDistance e).val < 4 := (shortDistance e).isLt
    have hdR : ((shortDistance e).val+1 : ℝ) ≤ 4 := by
      exact_mod_cast (by omega : (shortDistance e).val+1 ≤ 4)
    calc
      _ ≤ 4*(delta : ℝ) :=
        mul_le_mul_of_nonneg_right hdR (by norm_num [delta])
      _ ≤ 3 := by norm_num [delta]
      _ ≤ Real.pi := Real.pi_gt_three.le
  have ht' : (cosLower (shortDistance e) : ℝ) ≤
      Real.cos (((shortDistance e).val+1 : ℝ)*(delta : ℝ)) := by
    exact_mod_cast ht
  rw [phase_cos_eq_shortArc]
  exact ht'.trans (Real.cos_le_cos_of_nonneg_of_le_pi harc.1 hsmall harc.2)

theorem actual_coefficient_lower (x : Params) (hx : RootBox x)
    (e : Fin 36) (g : Fin 9 → ℝ) (hg : Admissible g) :
    (lowerCoefficient e : ℝ) ≤
      conductance x e * Real.cos (phase (fun k => (frequency e k : ℝ)) g) := by
  let i := Fin.castAdd 18 (pairIndices e).1
  let j := Fin.castAdd 18 (pairIndices e).2
  let B := intervalState18 i j
  let c := cosLower (shortDistance e)
  have hk : Exact.Interval.Contains B (realKron x i j) := realKron_contains x hx i j
  have hnonneg : 0 ≤ realKron x i j :=
    (show (0 : ℝ) ≤ B.lo by exact_mod_cast
      anchor_conductances_nonneg (pairIndices e).1 (pairIndices e).2).trans hk.1
  have h := signed_conductance_lower hnonneg hk.1 hk.2 (actual_cosine_lower e g hg)
  have hscaled := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
  by_cases hc : 0 ≤ c
  · have hcR : (0 : ℝ) ≤ c := by exact_mod_cast hc
    simpa only [lowerCoefficient,conductance,i,j,B,c,ite_eq_left hc,ite_eq_left hcR,
      Rat.cast_mul,Rat.cast_ofNat,mul_assoc] using hscaled
  · have hcR : ¬ (0 : ℝ) ≤ c := by exact_mod_cast hc
    simpa only [lowerCoefficient,conductance,i,j,B,c,ite_eq_right hc,ite_eq_right hcR,
      Rat.cast_mul,Rat.cast_ofNat,mul_assoc] using hscaled

/-- Every actual second derivative on the complete nine-gap domain is
nonnegative. No fixed symmetry subspace or sample point occurs. -/
theorem actual_hessian_nonneg (x : Params) (hx : RootBox x)
    (g : Fin 9 → ℝ) (hg : Admissible g) (v : Fin 9 → ℝ) :
    0 ≤ second (fun e k => (frequency e k : ℝ))
      (fun e => -conductance x e) g v := by
  apply second_nonneg_of_coefficient_lower
    (fun e k => (frequency e k : ℝ)) (conductance x)
    (fun e => (lowerCoefficient e : ℝ)) g v
    (fun e => actual_coefficient_lower x hx e g hg)
  exact checked_quadratic_nonneg frequency lowerCoefficient hessianCertificate hessian_checked v

theorem actual_domain_minimum (x : Params) (hx : RootBox x)
    (g : Fin 9 → ℝ) (hg : Admissible g)
    (hstationary : first (fun e k => (frequency e k : ℝ))
      (fun e => -conductance x e) (candidateGaps x)
      (fun k => g k-candidateGaps x k) = 0) :
    reducedEnergy x (candidateGaps x) ≤ reducedEnergy x g :=
  full_domain_minimum _ _ _ _ (candidateGaps_admissible x hx) hg
    (fun y hy v => actual_hessian_nonneg x hx y hy v) hstationary

end DiskCovering.N12.Lower.Candidate

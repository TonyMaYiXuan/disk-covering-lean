module

public import DiskCovering.N30.Lower.Candidate.Bernstein.MatrixBinding
public import DiskCovering.N30.Lower.Candidate.Stationary

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.Bernstein

open DiskCovering.N30.Lower.Candidate.Stress Force.Stress DiskCovering.Exact.Interval
open scoped BigOperators

noncomputable section

def tailNorm (h : Anchor → ℝ) := ∑ d : I15, h d.succ^2
theorem norm_split (h : Anchor → ℝ) (hh : h 0=0) : ∑ j, h j^2=tailNorm h := by
  rw [Fin.sum_univ_succ,hh]
  simp [tailNorm]

theorem tail_phase (m : Bucket) (h : Anchor → ℝ) (hh : h 0=0) :
    Energy.Analytic.CosinePolynomial.phase (fun j => (frequency m j : ℝ)) h =
      ∑ d : I15, (freqQ m d : ℝ)*h d.succ := by
  rw [Energy.Analytic.CosinePolynomial.phase,Fin.sum_univ_succ,hh,mul_zero,zero_add]
  simp [freqQ]

theorem mode_budget (m : Bucket) :
    0 ≤ (epsilon m (modeAt m).factor : ℝ) ∧
    |(amplitude m : ℝ)| * (maxRadiusQ m : ℝ)^4/24 ≤ (remQ (modeAt m).factor : ℝ) := by
  let c := (modeAt m).factor
  have checked := mode_envelopes m
  unfold envelopeCheck at checked
  have h := of_decide_eq_true checked
  refine ⟨Rat.cast_nonneg.mpr h.1, ?_⟩
  have bound : ((|amplitude m| * (maxRadiusQ m)^4/24 : ℚ) : ℝ) ≤
      (remQ c : ℝ) := Rat.cast_le.mpr h.2.1
  push_cast at bound
  exact bound

theorem proposed_curvature (base : ℝ) (x h : Anchor → ℝ) (hx : ∀ i, 0≤x i) (hs : ∑ i,x i=1)
    (hzero : h 0=0) :
    ((roundedModes.shift : ℝ)/10^18 - 5999/10^9)*tailNorm h ≤
    Energy.Analytic.CosinePolynomial.second Energy.Harmonic.HarmonicFourier.rawFrequencyReal proposedCoeffs (thetaAt base x) h := by
  let δ (m : Bucket) : ℝ := epsilon m (modeAt m).factor
  let γ : ℝ := (roundedModes.shift : ℝ)/10^18
  have hh := Energy.Analytic.BernsteinCosine.quadratic_lower freqQ (fun m => (amplitude m : ℝ))
    centerPhase (fun m => (maxRadiusQ m : ℝ)) δ vertexPhase rounded remainderQ γ x
    (fun d : I15 => h d.succ) hx hs (fun m => (mode_budget m).1) vertex_bounded
    (fun m i j k => envelope_sound m _ _ (mode_envelopes m) i j k)
    (fun m => (mode_budget m).2) (fun i j k => quadratic_bind i j k _)
  have herr : ∑ m : Bucket, δ m*(∑ d : I15,(freqQ m d : ℝ)^2) ≤ (5999:ℝ)/10^9 := by
    have he : ∑ m : Bucket, epsilon m (modeAt m).factor*(∑ d : I15,(frequency m d.succ : ℚ)^2) ≤ 5999/10^9 := by
      simpa only [freqTable,DiskCovering.Exact.Certificate.FiniteTable.materialize_get] using total_angular_error
    have bound : ((∑ m : Bucket, epsilon m (modeAt m).factor *
        (∑ d : I15, (frequency m d.succ : ℚ)^2) : ℚ) : ℝ) ≤ ((5999/10^9 : ℚ) : ℝ) :=
      Rat.cast_le.mpr he
    push_cast at bound ⊢
    exact bound
  rw [← proposed_second_grouped]
  have hr : Energy.Simplex.SimplexBernstein.quadraticForm
      (Energy.Analytic.BernsteinCosine.cosineMatrix freqQ (fun m => (amplitude m : ℝ)) centerPhase vertexPhase x)
      (fun d : I15 => h d.succ) =
      Energy.Analytic.CosinePolynomial.second (fun m i => (frequency m i : ℝ)) (fun m => (grouped m : ℝ)) (thetaAt base x) h := by
    rw [Energy.Analytic.BernsteinCosine.cosineMatrix,Energy.Analytic.BernsteinCosine.quadraticForm_sum_smul]
    unfold Energy.Analytic.CosinePolynomial.second
    apply Finset.sum_congr rfl
    intro m _
    rw [simplex_phase m base x hs,tail_phase m h hzero,amplitude_eq,Rat.cast_neg]
  rw [hr] at hh
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left herr γ) (Finset.sum_nonneg (fun d _ => sq_nonneg (h d.succ)))).trans hh

theorem true_curvature (base : ℝ) (x h : Anchor → ℝ) (hx : ∀ i, 0≤x i) (hs : ∑ i,x i=1)
    (hzero : h 0=0) :
    (1/6000 : ℝ)*tailNorm h ≤
    Energy.Analytic.CosinePolynomial.second Energy.Harmonic.HarmonicFourier.rawFrequencyReal exactCoeffs (thetaAt base x) h := by
  have ha := (abs_le.mp (true_second_error (thetaAt base x) h)).1
  rw [norm_split h hzero] at ha
  have hp := proposed_curvature base x h hx hs hzero
  have hs' : (166667:ℝ)/10^9 ≤ (roundedModes.shift : ℝ)/10^18-5999/10^9 := by
    have bound : ((166667/10^9 : ℚ) : ℝ) ≤
        (((roundedModes.shift : ℚ)/10^18 - 5999/10^9 : ℚ) : ℝ) :=
      Rat.cast_le.mpr initial_checked.2.2.2
    push_cast at bound
    exact bound
  have hn : 0≤tailNorm h := Finset.sum_nonneg (fun d _ => sq_nonneg (h d.succ))
  have h := mul_le_mul_of_nonneg_right hs' hn
  linarith only [ha,hp,h,hn]

end
end DiskCovering.N30.Lower.Candidate.Bernstein

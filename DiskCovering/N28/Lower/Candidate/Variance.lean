module

public import DiskCovering.N28.Lower.Candidate.Bernstein.WholeSimplex
public import DiskCovering.N28.Lower.Candidate.Stationary
public import DiskCovering.Energy.Analytic.SegmentConvexity

@[expose] public section

/-! Curvature on the complete degree-two simplex integrates to the angular
displacement price charged by radial transport. The endpoint takes the
certified mode minorant along its segment. -/
namespace DiskCovering.N28.Lower.Candidate.Variance
open DiskCovering.Energy.Harmonic (targetVarianceGap)
open scoped BigOperators
open DiskCovering.Energy.Analytic.CosinePolynomial DiskCovering.Energy.Harmonic.HarmonicFourier DiskCovering.N28.Lower.Candidate.Response DiskCovering.N28.Lower.Candidate.ChordBudget DiskCovering.N28.Lower.Candidate.Fourier
noncomputable section

def direction (v : Fin 15 → ℝ) : Fin 16 → ℝ := Fin.cases 0 v

theorem direction_sq (v : Fin 15 → ℝ) : (∑ i, direction v i ^ 2) = ∑ j, v j^2 := by
  rw [Fin.sum_univ_succ]
  simp [direction]

def truePotential (θ : Fin 16 → ℝ) :=
  targetVarianceGap rods criticalWeight (harmonicNodes θ) radius (2/25)

theorem at_root_zero (θ : Fin 16 → ℝ) (h : harmonicNodes θ = criticalNodes) :
    truePotential θ = 0 := by
  simp only [truePotential,targetVarianceGap,h,root_energy,critical_rods_tight,sub_self,
    zero_pow (by decide : 2 ≠ 0),mul_zero,Finset.sum_const_zero,add_zero]

theorem curvature (θ : Fin 16 → ℝ) (v : Fin 15 → ℝ) (x : Fin 16 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1)
    (hmode : DiskCovering.N28.Lower.Candidate.Bernstein.wholeValue x v ≤
      second rawFrequencyReal dyadicCoefficients θ (direction v)) :
    (∑ i, v i^2)/200000 ≤ second rawFrequencyReal exactCoefficients θ (direction v) := by
  apply DiskCovering.N28.Lower.Candidate.Bernstein.true_hessian_lower x v hx hs _ _ hmode
  have he := hessian_error θ (direction v)
  rw [direction_sq,abs_sub_comm] at he
  exact (le_abs_self _).trans he

theorem segment_price (θ : Fin 16 → ℝ) (v : Fin 15 → ℝ)
    (hroot : harmonicNodes θ = criticalNodes)
    (hcritical : first rawFrequencyReal exactCoefficients θ (direction v) = 0)
    (hmode : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ x : Fin 16 → ℝ, (∀ i, 0 ≤ x i) ∧
      (∑ i, x i) = 1 ∧ DiskCovering.N28.Lower.Candidate.Bernstein.wholeValue x v ≤
      second rawFrequencyReal dyadicCoefficients (line θ (direction v) t) (direction v)) :
    (∑ i, v i^2)/400000 ≤ truePotential (line θ (direction v) 1) := by
  let h := direction v
  let γ := (∑ i, v i^2)/400000
  let P := fun t => evaluate rawFrequencyReal exactCoefficients (line θ h t) +
      ((2/25:ℝ)-1)*radius^2 - t^2*γ
  let P' := fun t => first rawFrequencyReal exactCoefficients (line θ h t) h - 2*t*γ
  let P'' := fun t => second rawFrequencyReal exactCoefficients (line θ h t) h - 2*γ
  have hp (t : ℝ) : HasDerivAt P (P' t) t := by
    have h₁ := (evaluate_line_deriv rawFrequencyReal exactCoefficients θ h t).add_const (((2/25:ℝ)-1)*radius^2)
    have h₂ := (((hasDerivAt_id t).pow 2).mul_const γ)
    convert h₁.sub h₂ using 1 <;> first | rfl | (dsimp [P,P']; ring)
  have hp' (t : ℝ) : HasDerivAt P' (P'' t) t := by
    have h₁ := first_line_deriv rawFrequencyReal exactCoefficients θ h t
    have h₂ := (((hasDerivAt_id t).const_mul (2:ℝ)).mul_const γ)
    convert h₁.sub h₂ using 1 <;> first | rfl | (dsimp [P',P'']; ring)
  have hpos (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 ≤ P'' t := by
    obtain ⟨x,hx,hs,hm⟩ := hmode t ht
    have hh := curvature _ v x hx hs hm
    change 0 ≤ second rawFrequencyReal exactCoefficients (line θ (direction v) t) (direction v)-
      2*((∑ i, v i^2)/400000)
    linarith
  have hzero : P 0 = 0 := by
    dsimp only [P]
    rw [line_zero,← variance_as_fourier]
    simpa only [truePotential,zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero] using
      at_root_zero θ hroot
  have hfirst : P' 0 = 0 := by simp [P',h,hcritical]
  have hend := DiskCovering.Energy.Analytic.SegmentConvexity.endpoint_nonneg (fun t _ => hp t)
    (fun t _ => hp' t) hpos hzero hfirst
  change 0 ≤ evaluate rawFrequencyReal exactCoefficients (line θ h 1) + _ - (1:ℝ)^2*γ at hend
  rw [← variance_as_fourier] at hend
  change γ ≤ targetVarianceGap rods criticalWeight (harmonicNodes (line θ h 1)) radius (2/25)
  linarith

theorem segment_price_of_centers (hc : DiskCovering.N28.Lower.Candidate.Reaction.CenterBalance) (θ : Fin 16 → ℝ) (v : Fin 15 → ℝ)
    (hb : ∀ u ∈ boundaryNodes, harmonicNodes θ u = criticalNodes u)
    (hmode : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ x : Fin 16 → ℝ, (∀ i, 0 ≤ x i) ∧
      (∑ i, x i) = 1 ∧ DiskCovering.N28.Lower.Candidate.Bernstein.wholeValue x v ≤
      second rawFrequencyReal dyadicCoefficients (line θ (direction v) t) (direction v)) :
    (∑ i, v i^2)/400000 ≤ truePotential (line θ (direction v) 1) :=
  segment_price θ v (DiskCovering.N28.Lower.Candidate.Stationary.root_harmonic hc _ hb) (DiskCovering.N28.Lower.Candidate.Stationary.first_zero hc _ _ hb) hmode

end
end DiskCovering.N28.Lower.Candidate.Variance

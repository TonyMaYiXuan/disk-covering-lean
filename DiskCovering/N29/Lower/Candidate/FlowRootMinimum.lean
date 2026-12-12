module

public import DiskCovering.N29.Lower.Candidate.FlowRootCritical
public import DiskCovering.N29.Lower.Candidate.FlowRootColex
public import DiskCovering.N29.Lower.Candidate.FlowRootCompetitor

@[expose] public section

namespace DiskCovering.N29.Lower.Candidate.FlowRoot
open scoped BigOperators
open DiskCovering.N29.Lower.Candidate.FlowVariance DiskCovering.Energy.Harmonic.HarmonicFourier DiskCovering.Energy.Analytic.CosinePolynomial
noncomputable section

/-- Complement of the first colex block; permutation of the six indices
preserves the coefficient. This premise ranges only over the unpaid part. -/
def OtherCoefficients : Prop := ∀ (v : Direction) (t : Fin 6 → Anchor), ¬ included t →
    (1/10000:ℝ)*∑ i,v i^2 ≤ ∑ m,rawForm m t v

theorem potential_rotation (a b : ℝ) (g : V) :
    potential mass (physicalHarmonic (lifted a g)) radius =
    potential mass (physicalHarmonic (lifted b g)) radius := by
  rw [actual_potential, actual_potential]
  apply congrArg (fun x : ℝ => x + angularConstant)
  unfold evaluate
  apply Finset.sum_congr rfl
  intro m _
  have he : phase (rawFrequencyReal m) (lifted a g) = phase (rawFrequencyReal m) (lifted b g) := by
    rcases m with pair | four
    · simp only [raw_phase_pair,lifted]; ring
    · simp only [raw_phase_fourth,lifted]; ring
  rw [he]

private def blendGaps (g h : V) (t : ℝ) : V := fun i => (1-t)*g i+t*h i

private theorem lifted_blend (a : ℝ) (g h : V) (t : ℝ) :
    lifted a (blendGaps g h t) = line (lifted a g) (fun i => lifted a h i-lifted a g i) t := by
  funext i
  have he (j : Anchor) : (if j.val < i.val then blendGaps g h t j else 0) =
      (1-t)*(if j.val < i.val then g j else 0)+t*(if j.val < i.val then h j else 0) := by
    split <;> simp_all [blendGaps]
  simp only [lifted,line,DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum,he,Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

theorem minimum_of_complement (other : OtherCoefficients) (a : ℝ) (g₀ : V)
    (h0sum : ∑ i,g₀ i=1) (h0cap : ∀ i,g₀ i ≤ DiskCovering.N29.Lower.Candidate.FlowBlock.cap)
    (value : potential mass (physicalHarmonic (lifted a g₀)) radius = 0)
    (stationary : ∀ h : V, deriv (fun u =>
      potential mass (physicalHarmonic (line (lifted a g₀) h u)) radius) 0 = 0)
    (b : ℝ) (g : V) (hsum : ∑ i,g i=1) (hcap : ∀ i,g i ≤ DiskCovering.N29.Lower.Candidate.FlowBlock.cap) :
    0 ≤ potential mass (physicalHarmonic (lifted b g)) radius := by
  let θ := lifted a g₀
  let d : V := fun i => lifted a g i-θ i
  let v : Direction := fun i => d i.succ
  have hext : extend v = d := by
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    simp [extend,d,θ,lifted,DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_zero]
  have hpath (t : ℝ) : lifted a (blendGaps g₀ g t) = line θ d t := lifted_blend a g₀ g t
  have curvature (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      0 ≤ second rawFrequencyReal trueCoeff (line θ d t) d := by
    have hs : ∑ i,blendGaps g₀ g t i=1 := by
      simp only [blendGaps,Finset.sum_add_distrib,← Finset.mul_sum,h0sum,hsum]; ring
    have hc (i) : blendGaps g₀ g t i ≤ DiskCovering.N29.Lower.Candidate.FlowBlock.cap := by
      dsimp [blendGaps]
      linarith only [mul_le_mul_of_nonneg_left (h0cap i) (sub_nonneg.mpr ht.2),
        mul_le_mul_of_nonneg_left (hcap i) ht.1]
    have h := physical_colex_lower a (blendGaps g₀ g t) hs hc v (other v)
    rw [physical_second,line_zero,hpath,hext] at h
    have hh : 0 ≤ ∑ i,v i^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [h,hh]
  have zero := stationary d
  have hfirst : first rawFrequencyReal trueCoeff θ d = 0 := by
    change deriv (fun u => potential mass (physicalHarmonic (line θ d u)) radius) 0 = 0 at zero
    simp only [actual_potential] at zero
    rw [((evaluate_line_deriv rawFrequencyReal trueCoeff θ d 0).add_const angularConstant).deriv,
      line_zero] at zero
    exact zero
  have hm := line_minimum rawFrequencyReal trueCoeff θ d curvature hfirst
  have h1 : line θ d 1 = lifted a g := by funext i; simp [line,d]
  rw [h1] at hm
  rw [← potential_rotation a b g,actual_potential]
  rw [actual_potential] at value
  change evaluate rawFrequencyReal trueCoeff θ+angularConstant=0 at value
  linarith only [hm,value]

/-- Every phase and rod here belongs to the actual receiver placement.
The checked first block and the complementary coefficient inequality are
combined at the second derivative before integrating from the same KKT root. -/
theorem placement_nonnegative_of_complement (other : OtherCoefficients)
    {n : ℕ} {d : Fin n → Point} {r : ℝ} (P : Residual.Receiver.CandidatePlacement d r) :
    0 ≤ potential mass (physicalHarmonic (Residual.Receiver.absoluteAngle P.base P.gap)) radius := by
  let g := competitorTurns P
  have hpos : 0 < 2*Real.pi := by positivity
  have hs : ∑ i,g i=1 := by
    simp only [g,competitorTurns,← Finset.sum_div,P.anchors_ordered.degree_one,div_self hpos.ne']
  have hc (i) : g i ≤ DiskCovering.N29.Lower.Candidate.FlowBlock.cap := by
    apply (div_le_iff₀ hpos).mpr
    have capEq : (Residual.Receiver00.cap : ℝ) = DiskCovering.N29.Lower.Candidate.FlowBlock.cap := by
      norm_num [Residual.Receiver00.cap, DiskCovering.N29.Lower.Candidate.FlowBlock.cap]
    rw [mul_comm DiskCovering.N29.Lower.Candidate.FlowBlock.cap, ←capEq]
    exact P.anchors_ordered.capped i
  rw [← show lifted P.base g = Residual.Receiver.absoluteAngle P.base P.gap from funext (placement_angle P)]
  exact minimum_of_complement other rootBase rootTurns root_turns_sum
    (fun j => (root_turns_bounds j).2) root_value root_stationary P.base g hs hc

end
end DiskCovering.N29.Lower.Candidate.FlowRoot

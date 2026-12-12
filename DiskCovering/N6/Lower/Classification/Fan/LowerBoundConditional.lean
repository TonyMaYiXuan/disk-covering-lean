module

public import DiskCovering.N6.Lower.Classification.Fan.CandidateAngles
public import DiskCovering.N6.Lower.Classification.Fan.Response
public import DiskCovering.N6.Lower.Classification.Fan.ConvexityConditional
public import DiskCovering.Energy.Harmonic.HarmonicFourierDifferential
public import DiskCovering.Energy.Harmonic.HarmonicEdgeUnique
public import DiskCovering.Energy.Analytic.SegmentConvexity
public import DiskCovering.Energy.Harmonic.TargetVarianceAnalysis

@[expose] public section

/-! The complete fan lower bound.  A competitor supplies its actual six
boundary angles and eighteen rods.  The same positive stress determines
one harmonic extension on the entire angle domain.  Exact contacts and
stationarity give the value and first derivative at the candidate; the
finite Hessian certificate controls the whole segment to the competitor.
The matrix and rod gates are explicit inputs to this continuous argument. -/

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace DiskCovering.N6.Lower.Classification.Fan.LowerBound
open DiskCovering.N6.Lower.Classification.Path (two_arcsin_radius_lt_59_50)
open Root (radius radius_pos)
open DiskCovering.Energy.Harmonic (harmonic_edge_difference_unique harmonic_variance_lower_bound targetVarianceGap targetVarianceGap_zero_of_contacts weightedRodLength_pos_of_targetVarianceGap)
open DiskCovering.Energy.Graph (divergence weightedForce)
open Geometry.Basic (cross dot length length_le_of_sq_le length_nonneg length_sq sqNorm vsub)

open Geometry.SixDisk
open scoped BigOperators
open DiskCovering.N6.Lower.Classification.Fan.FourierData DiskCovering.N6.Lower.Classification.Fan.FiniteCertificate
noncomputable section

def candidateBoundary : Anchor → ℝ := fun i => candidateAngle i.castSucc

theorem net_anchor (θ : Anchor → ℝ) (i : Anchor) :
    DiskCovering.N6.Lower.Classification.Fan.Fourier.net θ (Fin.castAdd 8 i) = anglePoint (θ i) :=
  DiskCovering.Energy.Harmonic.DirichletResponse.realization_anchor DiskCovering.N6.Lower.Classification.Fan.Fourier.T θ i

theorem net_free (θ : Anchor → ℝ) :
    ∀ v ∉ anchors, divergence (fun e => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges DiskCovering.N6.Lower.Classification.Fan.Stress.weight (DiskCovering.N6.Lower.Classification.Fan.Fourier.net θ)) v = (0,0) := by
  refine Fin.addCases (m := 6) (n := 8) ?_ ?_
  · intro i hi
    exact False.elim (hi (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  · intro i _
    exact DiskCovering.N6.Lower.Classification.Fan.Response.harmonic_balance θ i

private theorem candidate_free :
    ∀ v ∉ anchors, divergence (fun e => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges DiskCovering.N6.Lower.Classification.Fan.Stress.weight candidatePoint) v = (0,0) := by
  refine Fin.addCases (m := 6) (n := 8) ?_ ?_
  · intro i hi
    exact False.elim (hi (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  · intro i _
    exact DiskCovering.N6.Lower.Classification.Fan.Stress.candidate_free_balance i

/-- Harmonic uniqueness is needed only on edge differences.  Consequently
no extra invertibility or graph-connectivity assertion enters the contact
or equilibrium transport. -/
theorem candidate_edge_difference (e : Edge) :
    vsub (DiskCovering.N6.Lower.Classification.Fan.Fourier.net candidateBoundary (edges e).1)
      (DiskCovering.N6.Lower.Classification.Fan.Fourier.net candidateBoundary (edges e).2) =
      vsub (candidatePoint (edges e).1) (candidatePoint (edges e).2) := by
  apply harmonic_edge_difference_unique edges DiskCovering.N6.Lower.Classification.Fan.Stress.weight
    (DiskCovering.N6.Lower.Classification.Fan.Fourier.net candidateBoundary) candidatePoint anchors DiskCovering.N6.Lower.Classification.Fan.Stress.weight_pos
    ?_ (net_free candidateBoundary) candidate_free e
  intro v hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
  rw [net_anchor]
  exact candidateAngle_point i

theorem candidate_net_contacts (e : Edge) :
    sqDist (DiskCovering.N6.Lower.Classification.Fan.Fourier.net candidateBoundary (edges e).1)
      (DiskCovering.N6.Lower.Classification.Fan.Fourier.net candidateBoundary (edges e).2) = radius^2 := by
  change sqNorm (vsub (DiskCovering.N6.Lower.Classification.Fan.Fourier.net candidateBoundary (edges e).1)
    (DiskCovering.N6.Lower.Classification.Fan.Fourier.net candidateBoundary (edges e).2)) = radius^2
  rw [candidate_edge_difference]
  exact candidate_contacts e

theorem candidate_net_force :
    weightedForce edges DiskCovering.N6.Lower.Classification.Fan.Stress.weight (DiskCovering.N6.Lower.Classification.Fan.Fourier.net candidateBoundary) =
      weightedForce edges DiskCovering.N6.Lower.Classification.Fan.Stress.weight candidatePoint := by
  funext e
  simp only [weightedForce, candidate_edge_difference]

theorem candidate_variance_zero :
    targetVarianceGap edges DiskCovering.N6.Lower.Classification.Fan.Stress.weight (DiskCovering.N6.Lower.Classification.Fan.Fourier.net candidateBoundary)
      radius (3/16) = 0 :=
  targetVarianceGap_zero_of_contacts edges DiskCovering.N6.Lower.Classification.Fan.Stress.weight (DiskCovering.N6.Lower.Classification.Fan.Fourier.net candidateBoundary)
    radius (3/16) DiskCovering.N6.Lower.Classification.Fan.Stress.weight_sum candidate_net_contacts

/-- The Fourier first derivative is the derivative of the actual geometric
functional.  Radial boundary forces do no work on tangent velocities;
every free-node resultant vanishes. -/
theorem candidate_first_zero (h : Anchor → ℝ) :
    DiskCovering.Energy.Analytic.CosinePolynomial.first DiskCovering.N6.Lower.Classification.Fan.Fourier.frequencyReal DiskCovering.N6.Lower.Classification.Fan.Fourier.coefficient
      candidateBoundary h = 0 := by
  have hwork : ∀ v, dot
      (divergence (fun e => (edges e).1) (fun e => (edges e).2)
        (weightedForce edges DiskCovering.N6.Lower.Classification.Fan.Stress.weight (DiskCovering.N6.Lower.Classification.Fan.Fourier.net candidateBoundary)) v)
      (DiskCovering.Energy.Harmonic.HarmonicFourier.velocity DiskCovering.N6.Lower.Classification.Fan.Fourier.H candidateBoundary h v) = 0 := by
    refine Fin.addCases (m := 6) (n := 8) ?_ ?_
    · intro i
      rw [candidate_net_force,
        show DiskCovering.N6.Lower.Classification.Fan.Fourier.H = DiskCovering.Energy.Harmonic.DirichletResponse.fullResponse DiskCovering.N6.Lower.Classification.Fan.Fourier.T from rfl,
        DiskCovering.Energy.Harmonic.HarmonicFourier.fullResponse_anchor_velocity]
      calc
        _ = h i * DiskCovering.N6.Lower.Classification.Fan.Stress.cross (candidatePoint (Fin.castAdd 8 i))
            (divergence (fun e => (edges e).1) (fun e => (edges e).2)
              (weightedForce edges DiskCovering.N6.Lower.Classification.Fan.Stress.weight candidatePoint) (Fin.castAdd 8 i)) := by
          rw [← candidateAngle_point i]
          simp only [candidateBoundary, anglePoint, dot, DiskCovering.N6.Lower.Classification.Fan.Stress.cross]
          ring
        _ = 0 := by rw [DiskCovering.N6.Lower.Classification.Fan.Stress.candidate_boundary_tangent, mul_zero]
    · intro i
      rw [candidate_net_force, DiskCovering.N6.Lower.Classification.Fan.Stress.candidate_free_balance]
      simp [dot]
  exact DiskCovering.N6.Lower.Classification.Fan.Fourier.first_zero_of_contacts_work candidateBoundary h candidate_net_contacts hwork

/-- The candidate supports the target-variance functional on the entire
sharp gap domain.  The two ear deficits are nonnegative at the target and
zero at the candidate.  Subtracting their product gives exactly the mixed
Hessian correction certified in `Convexity.hessian_lower`. -/
theorem target_variance_nonneg_of
    (hmat : ∀ t : Tuple, DiskCovering.Energy.Graph.GramDomination.check (matrix t) (certificate t) = true)
    (η : Fin 7 → ℝ)
    (hcycle : η 6 = η 0+2*Real.pi) (hzero : η 0 = 0)
    (hsharp : ∀ i, DiskCovering.N6.Lower.Classification.Fan.AngleSimplex.gap η i ≤ 2*Real.arcsin radius) :
    0 ≤ targetVarianceGap edges DiskCovering.N6.Lower.Classification.Fan.Stress.weight
      (DiskCovering.N6.Lower.Classification.Fan.Fourier.net (fun i => η i.castSucc)) radius (3/16) := by
  let h : Anchor → ℝ := fun i => η i.castSucc-candidateBoundary i
  let C : ℝ := (49/1000 : ℝ)*(-h 1)*(h 4-h 5)
  let q : ℝ → ℝ := fun t =>
    DiskCovering.Energy.Analytic.CosinePolynomial.evaluate DiskCovering.N6.Lower.Classification.Fan.Fourier.frequencyReal DiskCovering.N6.Lower.Classification.Fan.Fourier.coefficient
      (DiskCovering.Energy.Analytic.CosinePolynomial.line candidateBoundary h t) + (3/16-1)*radius^2-C*t^2
  let q' : ℝ → ℝ := fun t =>
    DiskCovering.Energy.Analytic.CosinePolynomial.first DiskCovering.N6.Lower.Classification.Fan.Fourier.frequencyReal DiskCovering.N6.Lower.Classification.Fan.Fourier.coefficient
      (DiskCovering.Energy.Analytic.CosinePolynomial.line candidateBoundary h t) h-2*C*t
  let q'' : ℝ → ℝ := fun t =>
    DiskCovering.Energy.Analytic.CosinePolynomial.second DiskCovering.N6.Lower.Classification.Fan.Fourier.frequencyReal DiskCovering.N6.Lower.Classification.Fan.Fourier.coefficient
      (DiskCovering.Energy.Analytic.CosinePolynomial.line candidateBoundary h t) h-2*C
  have hh0 : h 0 = 0 := by simp [h,candidateBoundary,hzero]
  have hcap : ∀ i, DiskCovering.N6.Lower.Classification.Fan.AngleSimplex.gap η i ≤ (59/50 : ℝ) :=
    fun i => (hsharp i).trans two_arcsin_radius_lt_59_50.le
  have hcandidate : ∀ i, DiskCovering.N6.Lower.Classification.Fan.AngleSimplex.gap candidateAngle i ≤ (59/50 : ℝ) :=
    fun i => (candidateAngle_gap_lt_59_50 i).le
  have hsegment (t : ℝ) :
      (fun i : Anchor => (DiskCovering.N6.Lower.Classification.Fan.AngleSimplex.segment candidateAngle η t) i.castSucc) =
        DiskCovering.Energy.Analytic.CosinePolynomial.line candidateBoundary h t := rfl
  have hsecond : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q'' t := by
    intro t ht
    have hs := DiskCovering.N6.Lower.Classification.Fan.Convexity.hessian_lower_of hmat (DiskCovering.N6.Lower.Classification.Fan.AngleSimplex.segment candidateAngle η t) h
      (DiskCovering.N6.Lower.Classification.Fan.AngleSimplex.segment_cycle candidateAngle_cycle hcycle t)
      (DiskCovering.N6.Lower.Classification.Fan.AngleSimplex.segment_start candidateAngle_zero hzero t)
      (DiskCovering.N6.Lower.Classification.Fan.AngleSimplex.segment_gap hcandidate hcap ht) hh0
    rw [hsegment] at hs
    have hcorr : 2*C = 2*(49/1000 : ℝ)*(-h 1)*(h 4-h 5) := by dsimp [C]; ring
    rw [← hcorr] at hs
    have hn : 0 ≤ (1/1000 : ℝ)*(∑ i : Fin 5, (h i.succ)^2) := by positivity
    exact hn.trans hs
  have hq : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt q (q' t) t := by
    intro t _
    have hquad : HasDerivAt (fun s : ℝ => C*s^2) (2*C*t) t := by
      have hp : HasDerivAt (fun s : ℝ => s^2) (2*t) t := by
        simpa using (hasDerivAt_pow 2 t)
      have hc := hp.const_mul C
      have hvalue : C*(2*t) = 2*C*t := by ring
      rw [hvalue] at hc
      exact hc
    exact ((DiskCovering.Energy.Analytic.CosinePolynomial.evaluate_line_deriv DiskCovering.N6.Lower.Classification.Fan.Fourier.frequencyReal DiskCovering.N6.Lower.Classification.Fan.Fourier.coefficient
      candidateBoundary h t).add_const ((3/16-1)*radius^2)).sub hquad
  have hq' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt q' (q'' t) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ => 2*C*s) (2*C) t := by
      simpa using (hasDerivAt_id t).const_mul (2*C)
    exact (DiskCovering.Energy.Analytic.CosinePolynomial.first_line_deriv DiskCovering.N6.Lower.Classification.Fan.Fourier.frequencyReal DiskCovering.N6.Lower.Classification.Fan.Fourier.coefficient
      candidateBoundary h t).sub hlin
  have hq0 : q 0 = 0 := by
    have hz := candidate_variance_zero
    rw [DiskCovering.N6.Lower.Classification.Fan.Fourier.targetVariance_representation] at hz
    simpa [q] using hz
  have hq'0 : q' 0 = 0 := by
    simp [q',candidate_first_zero]
  have hd0 : 0 ≤ -h 1 := by
    have hs := hsharp 0
    have he := candidateAngle_ear0
    change η 1-η 0 ≤ 2*Real.arcsin radius at hs
    change 0 ≤ -(η 1-candidateAngle 1)
    rw [hzero] at hs
    rw [candidateAngle_zero] at he
    linarith
  have hd4 : 0 ≤ h 4-h 5 := by
    have hs := hsharp 4
    have he := candidateAngle_ear4
    change η 5-η 4 ≤ 2*Real.arcsin radius at hs
    change 0 ≤ (η 4-candidateAngle 4)-(η 5-candidateAngle 5)
    linarith
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) hd0) hd4
  have hend : DiskCovering.Energy.Analytic.CosinePolynomial.line candidateBoundary h 1 =
      (fun i : Anchor => η i.castSucc) := by
    funext i
    simp [DiskCovering.Energy.Analytic.CosinePolynomial.line,h]
  have hq1 := DiskCovering.Energy.Analytic.SegmentConvexity.endpoint_nonneg hq hq' hsecond hq0 hq'0
  change 0 ≤ DiskCovering.Energy.Analytic.CosinePolynomial.evaluate DiskCovering.N6.Lower.Classification.Fan.Fourier.frequencyReal DiskCovering.N6.Lower.Classification.Fan.Fourier.coefficient
    (DiskCovering.Energy.Analytic.CosinePolynomial.line candidateBoundary h 1)+(3/16-1)*radius^2-C*1^2 at hq1
  rw [hend] at hq1
  rw [DiskCovering.N6.Lower.Classification.Fan.Fourier.targetVariance_representation]
  nlinarith only [hq1,hC]

/-- The certified length cap gives a strict rational margin in the scalar
variance inequality: (3/16)*(1+13/10)^2 = 1587/1600 < 1. -/
private theorem variance_condition {x : ℝ} (hx : 0 ≤ x)
    (hsq : x^2 ≤ (169/100 : ℝ)*radius^2) :
    (3/16 : ℝ)*(x+radius)^2 ≤ radius^2 := by
  have hr := radius_pos
  have hb : x ≤ (13/10 : ℝ)*radius := by
    apply (sq_le_sq₀ hx (mul_nonneg (by norm_num : (0 : ℝ) ≤ 13/10) hr.le)).mp
    calc
      x^2 ≤ (169/100 : ℝ)*radius^2 := hsq
      _ = ((13/10 : ℝ)*radius)^2 := by ring
  have hp := mul_le_mul_of_nonneg_right hb hr.le
  nlinarith [sq_nonneg radius]

/-- Every actual fan realization requires at least the exact six-disk
radius.  The angle lift, rod bounds, harmonic balance, contact derivative,
full-domain convexity, and positive flow budget are all supplied by the
preceding proved modules. -/
theorem fan_radius_le_of
    (hmat : ∀ t : Tuple, DiskCovering.Energy.Graph.GramDomination.check (matrix t) (certificate t) = true)
    (hrod : ∀ (t : Tuple) (e : Edge),
      (∑ k : PairMode, rodUpper e k t) ≤ (169/100 : ℚ)*DiskCovering.N6.Lower.Classification.Fan.StressCircuit.b3.lo)
    {σ : ℝ} (M : FanRods radius σ) : radius ≤ σ := by
  let η : Fin 7 → ℝ := DiskCovering.N6.Lower.Classification.Fan.AngleSimplex.normalized M.angle
  let θ : Anchor → ℝ := fun i => η i.castSucc
  let z : Vertex → Point := fun v => rotateBack (M.angle 0) (actualPoint M v)
  have hzero : η 0 = 0 := DiskCovering.N6.Lower.Classification.Fan.AngleSimplex.normalized_start M.angle
  have hcycle : η 6 = η 0+2*Real.pi := DiskCovering.N6.Lower.Classification.Fan.AngleSimplex.normalized_cycle M.cycle
  have hsharp : ∀ i, DiskCovering.N6.Lower.Classification.Fan.AngleSimplex.gap η i ≤ 2*Real.arcsin radius := by
    intro i
    rw [show η=DiskCovering.N6.Lower.Classification.Fan.AngleSimplex.normalized M.angle from rfl,DiskCovering.N6.Lower.Classification.Fan.AngleSimplex.normalized_gap]
    exact M.gap_le i
  have hcap : ∀ i, DiskCovering.N6.Lower.Classification.Fan.AngleSimplex.gap η i ≤ (59/50 : ℝ) :=
    fun i => (hsharp i).trans two_arcsin_radius_lt_59_50.le
  have hgap : 0 ≤ targetVarianceGap edges DiskCovering.N6.Lower.Classification.Fan.Stress.weight (DiskCovering.N6.Lower.Classification.Fan.Fourier.net θ) radius (3/16) :=
    target_variance_nonneg_of hmat η hcycle hzero hsharp
  have hanchors : ∀ v ∈ anchors, DiskCovering.N6.Lower.Classification.Fan.Fourier.net θ v = z v := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    rw [net_anchor]
    change anglePoint (η i.castSucc) =
      rotateBack (M.angle 0) (actualPoint M (Fin.castAdd 8 i))
    rw [actualPoint_anchor]
    change anglePoint (η i.castSucc) =
      rotateBack (M.angle 0) (anglePoint (M.angle i.castSucc))
    rw [rotateBack_anglePoint]
    rfl
  have hc : ∀ e, (3/16 : ℝ)*(length (vsub (DiskCovering.N6.Lower.Classification.Fan.Fourier.net θ (edges e).1)
      (DiskCovering.N6.Lower.Classification.Fan.Fourier.net θ (edges e).2))+radius)^2 ≤ radius^2 := by
    intro e
    apply variance_condition (length_nonneg _)
    have hs := DiskCovering.N6.Lower.Classification.Fan.Convexity.rod_bound_of hrod η hcycle hzero hcap e
    simpa only [length_sq,sqNorm,vsub,sqDist] using hs
  have hrods : ∀ e, length (vsub (z (edges e).1) (z (edges e).2)) ≤ σ := by
    intro e
    apply length_le_of_sq_le M.radius_nonneg
    change sqDist (rotateBack (M.angle 0) (actualPoint M (edges e).1))
      (rotateBack (M.angle 0) (actualPoint M (edges e).2)) ≤ σ^2
    rw [rotateBack_sqDist]
    exact actualPoint_rods M e
  exact harmonic_variance_lower_bound edges DiskCovering.N6.Lower.Classification.Fan.Stress.weight (DiskCovering.N6.Lower.Classification.Fan.Fourier.net θ) z anchors
    radius_pos (fun e => (DiskCovering.N6.Lower.Classification.Fan.Stress.weight_pos e).le) DiskCovering.N6.Lower.Classification.Fan.Stress.weight_sum hanchors
    (net_free θ) hc hgap
    (weightedRodLength_pos_of_targetVarianceGap edges DiskCovering.N6.Lower.Classification.Fan.Stress.weight (DiskCovering.N6.Lower.Classification.Fan.Fourier.net θ)
      radius_pos (by norm_num) (fun e => (DiskCovering.N6.Lower.Classification.Fan.Stress.weight_pos e).le) DiskCovering.N6.Lower.Classification.Fan.Stress.weight_sum hgap)
    hrods

end
end DiskCovering.N6.Lower.Classification.Fan.LowerBound

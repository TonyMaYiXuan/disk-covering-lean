module

public import DiskCovering.N23.Lower.Candidate.RootFacts
public import DiskCovering.N23.Lower.Candidate.ModalChecks
public import DiskCovering.N23.Lower.Candidate.SourceChecks
public import DiskCovering.N23.Lower.Candidate.MatrixChecks

@[expose] public section

open DiskCovering.N23.Root.Internal (radius centers)

/-! Both continuous domain obligations are discharged: curvature on the
entire outer simplex, and all 99 penalties on the original physical gap
polytope. No KKT, symmetry, response, or angle-domain premise remains. -/
namespace DiskCovering.N23.Lower.Candidate.DomainFacts
open scoped BigOperators
open Energy.Analytic.CosinePolynomial DiskCovering.N23.Lower.Candidate.ModalCurvature
noncomputable section

theorem uniform_curvature (x : DiskCovering.N23.Lower.Candidate.Modal.Angle → ℝ) (hx : DiskCovering.N23.Lower.Candidate.AngleSimplex.Simplex x)
    (h : DiskCovering.N23.Lower.Candidate.Modal.Direction → ℝ) :
    (1/20000 : ℝ)*(∑ i, h i^2) ≤
      second DiskCovering.N23.Lower.Candidate.Continuous.frequency (DiskCovering.N23.Lower.Candidate.Continuous.coefficient DiskCovering.N23.Lower.Candidate.RootFacts.data radius)
        (DiskCovering.N23.Lower.Candidate.Continuous.theta x) h := by
  have hm := full_simplex_curvature DiskCovering.N23.Lower.Candidate.Modal.supplied DiskCovering.N23.Lower.Candidate.ModalChecks.scalar_checks
    DiskCovering.N23.Lower.Candidate.MatrixChecks.checked x hx h
  have hb : (roundingBudget DiskCovering.N23.Lower.Candidate.Modal.supplied : ℝ) ≤ (1/10^8 : ℝ) := by
    have hq : roundingBudget DiskCovering.N23.Lower.Candidate.Modal.supplied ≤ (1/10^8 : ℚ) :=
      of_decide_eq_true DiskCovering.N23.Lower.Candidate.ModalChecks.budget_checked
    have hcast := (Rat.cast_le (K:=ℝ)).mpr hq
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] using hcast
  have hs := DiskCovering.N23.Lower.Candidate.SourceBinding.grouped_second DiskCovering.N23.Lower.Candidate.Modal.supplied DiskCovering.N23.Lower.Candidate.SourceChecks.checked (theta x) h
  have he := DiskCovering.N23.Lower.Candidate.SourceBinding.reduced_second_error (theta x) h
  have hsum : 0 ≤ ∑ i, h i^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hround := mul_le_mul_of_nonneg_right hb hsum
  have herror := (abs_le.mp he).1
  rw [hs] at herror
  have hid : second DiskCovering.N23.Lower.Candidate.SourceBinding.rawDirection DiskCovering.N23.Lower.Candidate.VariableTensor.rootCoefficient (theta x) h =
      second DiskCovering.N23.Lower.Candidate.Continuous.frequency (DiskCovering.N23.Lower.Candidate.Continuous.coefficient DiskCovering.N23.Lower.Candidate.RootFacts.data radius)
        (DiskCovering.N23.Lower.Candidate.Continuous.theta x) h := by
    rfl
  rw [hid] at herror
  norm_num [DiskCovering.N23.Lower.Candidate.RootResponse.error] at herror
  nlinarith [hm,hround]

theorem curvature (x : DiskCovering.N23.Lower.Candidate.Network.Anchor → ℝ) (hx : DiskCovering.N23.Lower.Candidate.AngleSimplex.Simplex x)
    (h : DiskCovering.N23.Lower.Candidate.Continuous.Direction → ℝ) :
    0 ≤ second DiskCovering.N23.Lower.Candidate.Continuous.frequency (DiskCovering.N23.Lower.Candidate.Continuous.coefficient DiskCovering.N23.Lower.Candidate.RootFacts.data radius)
      (DiskCovering.N23.Lower.Candidate.Continuous.theta x) h :=
  (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1/20000)
    (Finset.sum_nonneg fun i _ => sq_nonneg _)).trans (uniform_curvature x hx h)

theorem facts : DiskCovering.N23.Lower.Candidate.Continuous.DomainFacts DiskCovering.N23.Lower.Candidate.RootFacts.data radius where
  curvature := curvature
  penalty_bound := by
    intro g hg e
    exact DiskCovering.N23.Lower.Candidate.PhysicalPenalty.penalty_bound g hg e

end
end DiskCovering.N23.Lower.Candidate.DomainFacts

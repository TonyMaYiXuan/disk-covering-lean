module

public import DiskCovering.N23.Lower.Candidate.RootFacts
public import DiskCovering.N23.Lower.Candidate.ModalChecks
public import DiskCovering.N23.Lower.Candidate.SourceChecks
public import DiskCovering.N23.Lower.Candidate.MatrixChecks

@[expose] public section

open DiskCovering.N23.Internal (radius centers)

/-! Both continuous domain obligations are discharged: curvature on the
entire outer simplex, and all 99 penalties on the original physical gap
polytope. No KKT, symmetry, response, or angle-domain premise remains. -/
namespace DiskCovering.N23.Candidate.DomainFacts
open scoped BigOperators
open CosinePolynomial ModalCurvature
noncomputable section

theorem uniform_curvature (x : Modal.Angle → ℝ) (hx : AngleSimplex.Simplex x)
    (h : Modal.Direction → ℝ) :
    (1/20000 : ℝ)*(∑ i, h i^2) ≤
      second Continuous.frequency (Continuous.coefficient RootFacts.data radius)
        (Continuous.theta x) h := by
  have hm := full_simplex_curvature Modal.supplied ModalChecks.scalar_checks
    MatrixChecks.checked x hx h
  have hb : (roundingBudget Modal.supplied : ℝ) ≤ (1/10^8 : ℝ) := by
    have hq : roundingBudget Modal.supplied ≤ (1/10^8 : ℚ) :=
      of_decide_eq_true ModalChecks.budget_checked
    have hcast := (Rat.cast_le (K:=ℝ)).mpr hq
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] using hcast
  have hs := SourceBinding.grouped_second Modal.supplied SourceChecks.checked (theta x) h
  have he := SourceBinding.reduced_second_error (theta x) h
  have hsum : 0 ≤ ∑ i, h i^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hround := mul_le_mul_of_nonneg_right hb hsum
  have herror := (abs_le.mp he).1
  rw [hs] at herror
  have hid : second SourceBinding.rawDirection VariableTensor.rootCoefficient (theta x) h =
      second Continuous.frequency (Continuous.coefficient RootFacts.data radius)
        (Continuous.theta x) h := by
    rfl
  rw [hid] at herror
  norm_num [RootResponse.error] at herror
  nlinarith [hm,hround]

theorem curvature (x : Network.Anchor → ℝ) (hx : AngleSimplex.Simplex x)
    (h : Continuous.Direction → ℝ) :
    0 ≤ second Continuous.frequency (Continuous.coefficient RootFacts.data radius)
      (Continuous.theta x) h :=
  (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1/20000)
    (Finset.sum_nonneg fun i _ => sq_nonneg _)).trans (uniform_curvature x hx h)

theorem facts : Continuous.DomainFacts RootFacts.data radius where
  curvature := curvature
  penalty_bound := by
    intro g hg e
    exact PhysicalPenalty.penalty_bound g hg e

end
end DiskCovering.N23.Candidate.DomainFacts

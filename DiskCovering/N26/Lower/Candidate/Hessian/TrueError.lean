module

public import DiskCovering.N26.Lower.Candidate.Hessian.Ordered
public import DiskCovering.N26.Lower.Candidate.Hessian.ModeChecks
public import DiskCovering.N26.Lower.Candidate.ResponseClose
public import DiskCovering.N26.Lower.Candidate.Hessian.Grouped
meta import DiskCovering.N26.Lower.Candidate.Hessian.Ordered
meta import DiskCovering.N26.Lower.Candidate.Hessian.ModeChecks
meta import DiskCovering.N26.Lower.Candidate.ResponseClose

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate.Hessian
open scoped BigOperators
open Energy.Harmonic.HarmonicTensorBounds
open Energy.Harmonic.HarmonicFourier (rawFrequencyReal)
open DiskCovering.N26.Lower.Candidate.Response
noncomputable section

def Q (e : Rod) (j : Anchor) : ℝ := coord proposal e j
def W (e : Rod) : ℝ := weight proposal e
def sbar : ℝ := target proposal
def sourceRadiusSq : ℝ := Root.coordinates 2

end

def rowMass (e : Rod) : ℚ := ∑ j, |coord proposal e j|

def tensorBudget (n : Nat) : ℚ :=
  ∑ e, ((1/2^59)*(rowMass e+112/10^12)^n +
    weight proposal e*((rowMass e+112/10^12)^n-(rowMass e)^n))

private theorem tensor_checks : tensorBudget 2 ≤ 1/10^8 ∧ tensorBudget 4 ≤ 1/10^8 ∧
    (∑ e, weight proposal e*(rowMass e)^4) ≤ 32 ∧
    1/20 ≤ target proposal ∧
    target proposal-1/2^59 ≤ DiskCovering.N26.Lower.Candidate.StationaryLift.sb2.lo ∧
    DiskCovering.N26.Lower.Candidate.StationaryLift.sb2.hi ≤ target proposal+1/2^59 := by native_decide

noncomputable section

private theorem rowMass_cast (e : Rod) : mass (Q e)=(rowMass e:ℝ) := by
  unfold mass Q rowMass
  push_cast
  rfl

private theorem weight_nonneg (e : Rod) : 0 ≤ W e := by
  unfold W
  exact_mod_cast proposal_norms.1 e

private theorem moment_close :
    mass (quadraticMoment rootWeights D-quadraticMoment W Q) ≤ 1/10^8 ∧
    mass (quarticMoment rootWeights D-quarticMoment W Q) ≤ 1/10^8 := by
  have h := meanError rootWeights W D Q (fun e => (rowMass e:ℝ))
    (fun _ => (112/10^12 : ℝ)) (fun _ => (1/2^59 : ℝ))
    weight_nonneg rowMass_cast
    (fun e => by
      change (∑ j, |D e j - coord proposal e j|) ≤ _
      calc
        _ ≤ ∑ _ : Anchor, (7/10^12 : ℝ) := Finset.sum_le_sum fun j _ => responseEntry e j
        _ = _ := by norm_num) weights_near
  have a := tensor_checks.1
  have b := tensor_checks.2.1
  have a' := (Rat.cast_le (K := ℝ)).mpr a
  have b' := (Rat.cast_le (K := ℝ)).mpr b
  unfold tensorBudget at a' b'
  push_cast at a' b'
  exact ⟨h.1.trans a',h.2.trans b'⟩

private theorem multiplier_close :
    |(1/7:ℝ)/sourceRadiusSq| ≤ 3 ∧ |(1/7:ℝ)/sourceRadiusSq-(1/7:ℝ)/sbar| ≤ 1/10^15 := by
  have hs : (1/20:ℝ) ≤ sourceRadiusSq :=
    (show (1/20:ℝ) ≤ (DiskCovering.N26.Lower.Candidate.StationaryLift.sb2.lo:ℝ) by
      norm_num [DiskCovering.N26.Lower.Candidate.StationaryLift.sb2,Root.Tape.bound]).trans DiskCovering.N26.Lower.Candidate.StationaryLift.se2.1
  have ht : (1/20:ℝ) ≤ sbar := by
    have h := (Rat.cast_le (K := ℝ)).mpr tensor_checks.2.2.2.1
    push_cast at h
    exact h
  have hs0 : 0<sourceRadiusSq := by linarith
  have ht0 : 0<sbar := by linarith
  have near : |sbar-sourceRadiusSq| ≤ 1/2^59 := by
    have a := (Rat.cast_le (K := ℝ)).mpr tensor_checks.2.2.2.2.1
    have b := (Rat.cast_le (K := ℝ)).mpr tensor_checks.2.2.2.2.2
    push_cast at a b
    change sbar-1/2^59 ≤ (DiskCovering.N26.Lower.Candidate.StationaryLift.sb2.lo:ℝ) at a
    change (DiskCovering.N26.Lower.Candidate.StationaryLift.sb2.hi:ℝ) ≤ sbar+1/2^59 at b
    have c := DiskCovering.N26.Lower.Candidate.StationaryLift.se2
    change (DiskCovering.N26.Lower.Candidate.StationaryLift.sb2.lo:ℝ)≤sourceRadiusSq ∧ sourceRadiusSq≤(DiskCovering.N26.Lower.Candidate.StationaryLift.sb2.hi:ℝ) at c
    exact _root_.abs_le.mpr ⟨by linarith [c.2],by linarith [c.1]⟩
  constructor
  · rw [abs_of_pos (div_pos (by norm_num) hs0),div_le_iff₀ hs0]
    linarith
  · have id : (1/7:ℝ)/sourceRadiusSq-(1/7:ℝ)/sbar =
        (sbar-sourceRadiusSq)/(7*sourceRadiusSq*sbar) := by field_simp [hs0.ne',ht0.ne']
    rw [id,abs_div,abs_of_pos (by positivity : 0<7*sourceRadiusSq*sbar),div_le_iff₀ (by positivity)]
    have hm := mul_le_mul hs ht (by norm_num : (0:ℝ) ≤ 1/20) hs0.le
    nlinarith

private theorem fourth_mass : mass (quarticMoment W Q) ≤ 32 := by
  have h := mass_weighted W (fun e => quartic (Q e))
  simp only [mass_quartic,rowMass_cast,abs_of_nonneg (weight_nonneg _)] at h
  have bound := (Rat.cast_le (K := ℝ)).mpr tensor_checks.2.2.1
  push_cast at bound h
  exact h.trans bound

/-- The actual harmonic response and 88-root stress are within the absolute
    directional error budget on the entire angular torus. -/
theorem true_second_error (θ h : Anchor → ℝ) :
    |Energy.Analytic.CosinePolynomial.second rawFrequencyReal (moments rootWeights D sourceRadiusSq) θ h -
      groupedSecond proposalCoeffs θ h| ≤ (1/10^6 : ℝ)*(∑ j, h j^2) := by
  rw [proposal_second_eq]
  have he := secondError rootWeights W D Q sourceRadiusSq sbar θ h
  let K := quarticMoment rootWeights D
  let L := quarticMoment W Q
  let α := (1/7:ℝ)/sourceRadiusSq
  let β := (1/7:ℝ)/sbar
  have separate : α • K-β • L = α • (K-L)+(α-β) • L := by
    funext p
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have kg : mass (α • K-β • L) ≤ 3/10^8+32/10^15 := by
    rw [separate]
    apply (mass_add_le _ _).trans
    rw [mass_smul,mass_smul]
    have u := mul_le_mul multiplier_close.1 moment_close.2 (mass_nonneg _) (by norm_num : (0:ℝ) ≤ 3)
    have v := mul_le_mul multiplier_close.2 fourth_mass (mass_nonneg _) (by norm_num : (0:ℝ) ≤ 1/10^15)
    change |α| * mass (K-L)≤_ at u
    change |α-β| * mass L≤_ at v
    linarith
  apply he.trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  change 2*(5/7:ℝ)*mass (quadraticMoment rootWeights D-quadraticMoment W Q)+8*mass (α • K-β • L)≤_
  linarith [moment_close.1]

end
end DiskCovering.N26.Lower.Candidate.Hessian

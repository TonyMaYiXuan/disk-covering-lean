module

public import DiskCovering.N14.Lower.Candidate.Response
public import DiskCovering.N14.Lower.Candidate.CoefficientBounds
public import DiskCovering.N14.Configuration
meta import DiskCovering.N14.Lower.Candidate.Response
meta import DiskCovering.N14.Lower.Candidate.CoefficientBounds
meta import DiskCovering.N14.Configuration

@[expose] public section
/-! Direct interval control of the explicit response replaces the inverse
norm and residual-error argument. The interval is the original root box. -/
namespace DiskCovering.N14.Lower.Candidate.Response
open scoped BigOperators
open Root.PolynomialSemantics Exact.Interval
open Energy.Harmonic.HarmonicTensorBounds

def epsilon : ℚ := 1/10^16

def proposal (v : Vertex) (j : Anchor) : ℚ :=
  if v.val < 10 then (if v.val=j.val then 1 else 0)
  else ((DiskCovering.N14.Lower.Candidate.ResponseData.proposalRows[v.val-10]!)[j.val]! : ℚ)/DiskCovering.N14.Lower.Candidate.ResponseData.proposalScale

def proposalWeight (e : Edge) : ℚ :=
  (DiskCovering.N14.Lower.Candidate.ResponseData.proposalWeights[e.val]! : ℚ)/DiskCovering.N14.Lower.Candidate.ResponseData.proposalScale

def proposalTarget : ℚ :=
  (DiskCovering.N14.Lower.Candidate.ResponseData.proposalTarget : ℚ)/DiskCovering.N14.Lower.Candidate.ResponseData.proposalScale

def radiusBox : Bounds := ⟨Root.Input.radiusLo,Root.Input.radiusHi⟩

def boundsCheck : Bool := decide (
  (∀ i : Fin 22, ∀ j : Anchor,
    absUpper ((expr (freeIndex i) j-.const (proposal (freeIndex i) j)).enclose chartBox)
      ≤ epsilon/10) ∧
  (∀ e : Edge, absUpper ((Root.Program.weight e.val-.const (proposalWeight e)).enclose chartBox)
      ≤ epsilon) ∧
  absUpper (subBounds (mulBounds radiusBox radiusBox) (pointBounds proposalTarget)) ≤ epsilon ∧
  (1/10:ℚ) ≤ radiusBox.lo^2 ∧ (1/10:ℚ) ≤ proposalTarget ∧
  (∀ v : Vertex, (∀ j : Anchor, 0 ≤ proposal v j) ∧ ∑ j, proposal v j=1))

theorem bounds_actual_check : boundsCheck = true := by native_decide

private theorem checked :
    (∀ i : Fin 22, ∀ j : Anchor,
      absUpper ((expr (freeIndex i) j-.const (proposal (freeIndex i) j)).enclose chartBox)
        ≤ epsilon/10) ∧
    (∀ e : Edge, absUpper ((Root.Program.weight e.val-.const (proposalWeight e)).enclose chartBox)
        ≤ epsilon) ∧
    absUpper (subBounds (mulBounds radiusBox radiusBox) (pointBounds proposalTarget)) ≤ epsilon ∧
    (1/10:ℚ) ≤ radiusBox.lo^2 ∧ (1/10:ℚ) ≤ proposalTarget ∧
    (∀ v : Vertex, (∀ j : Anchor, 0 ≤ proposal v j) ∧ ∑ j, proposal v j=1) :=
  of_decide_eq_true bounds_actual_check

theorem entry_error (v : Vertex) (j : Anchor) :
    |matrix v j-(proposal v j : ℝ)| ≤ (epsilon : ℝ)/10 := by
  by_cases hv : v.val < 10
  · norm_num [matrix,expr,proposal,hv,Expr.eval,epsilon]
  · let i : Fin 22 := ⟨v.val-10, by omega⟩
    have he : freeIndex i=v := by apply Fin.ext; dsimp [freeIndex,i]; omega
    have hb := absUpper_sound
      ((expr (freeIndex i) j-.const (proposal (freeIndex i) j)).enclose_sound chartBox_contains)
    have hn : (absUpper ((expr (freeIndex i) j-
        .const (proposal (freeIndex i) j)).enclose chartBox) : ℝ) ≤ (epsilon : ℝ)/10 := by
      exact_mod_cast checked.1 i j
    rw [he] at hb hn
    exact hb.trans hn

theorem response_row_error (v : Vertex) :
    mass (fun j => matrix v j-(proposal v j : ℝ)) ≤ (epsilon : ℝ) := by
  calc
    _ ≤ ∑ _j : Anchor, (epsilon : ℝ)/10 :=
      Finset.sum_le_sum (fun j _ => entry_error v j)
    _ = _ := by simp; ring

theorem proposal_row_mass (v : Vertex) :
    mass (fun j => (proposal v j : ℝ)) = 1 := by
  have hp (j : Anchor) : (0 : ℝ) ≤ proposal v j := by
    exact_mod_cast (checked.2.2.2.2.2 v).1 j
  have hs : (∑ j : Anchor, (proposal v j : ℝ))=1 := by
    exact_mod_cast (checked.2.2.2.2.2 v).2
  simpa only [mass, abs_of_nonneg (hp _)] using hs

theorem weight_error (e : Edge) : |weight e-(proposalWeight e : ℝ)| ≤ (epsilon : ℝ) := by
  have hb := absUpper_sound
    ((Root.Program.weight e.val-.const (proposalWeight e)).enclose_sound chartBox_contains)
  have hn : (absUpper ((Root.Program.weight e.val-
      .const (proposalWeight e)).enclose chartBox) : ℝ) ≤ epsilon := by
    exact_mod_cast checked.2.1 e
  exact hb.trans hn

theorem target_bounds :
    (1/10 : ℝ) ≤ radius^2 ∧ (1/10 : ℝ) ≤ proposalTarget ∧
      |radius^2-(proposalTarget : ℝ)| ≤ (epsilon : ℝ) := by
  have hr : Contains radiusBox radius :=
    ⟨Root.radius_isRadius.1.le,Root.radius_isRadius.2.1.le⟩
  have hp : (0 : ℝ) ≤ Root.Input.radiusLo := by norm_num [Root.Input.radiusLo]
  have hsq := pow_le_pow_left₀ hp hr.1 2
  have hl : (1/10 : ℝ) ≤ (radiusBox.lo : ℝ)^2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr checked.2.2.2.1
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h
  have ht : (1/10 : ℝ) ≤ proposalTarget := by
    have h := (Rat.cast_le (K := ℝ)).mpr checked.2.2.2.2.1
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using h
  refine ⟨hl.trans hsq,ht,?_⟩
  have hb := absUpper_sound (subBounds_contains
    (mulBounds_contains hr hr) (pointBounds_contains proposalTarget))
  have hn : (absUpper (subBounds (mulBounds radiusBox radiusBox)
      (pointBounds proposalTarget)) : ℝ) ≤ epsilon := by exact_mod_cast checked.2.2.1
  simpa only [pow_two] using hb.trans hn

noncomputable def difference (e : Edge) (j : Anchor) : ℝ :=
  matrix (edges e).1 j-matrix (edges e).2 j

def proposalDifference (e : Edge) (j : Anchor) : ℚ :=
  proposal (edges e).1 j-proposal (edges e).2 j

theorem proposal_difference_mass (e : Edge) :
    mass (fun j => (proposalDifference e j : ℝ)) ≤ 2 := by
  have h := mass_sub_le (fun j => (proposal (edges e).1 j : ℝ))
    (fun j => (proposal (edges e).2 j : ℝ))
  rw [proposal_row_mass, proposal_row_mass] at h
  simpa only [proposalDifference, Rat.cast_sub, Pi.sub_def,one_add_one_eq_two] using h

theorem difference_error (e : Edge) :
    mass (fun j => difference e j-(proposalDifference e j : ℝ)) ≤ 2*(epsilon : ℝ) := by
  have hid : (fun j => difference e j-(proposalDifference e j : ℝ)) =
      (fun j => matrix (edges e).1 j-(proposal (edges e).1 j : ℝ)) -
      (fun j => matrix (edges e).2 j-(proposal (edges e).2 j : ℝ)) := by
    funext j
    simp only [difference,proposalDifference,Rat.cast_sub,Pi.sub_apply]
    ring
  rw [hid]
  exact (mass_sub_le _ _).trans (by
    have hl := response_row_error (edges e).1
    have hr := response_row_error (edges e).2
    linarith)

theorem difference_mass (e : Edge) : mass (difference e) ≤ 3 := by
  have h := mass_le_mass_sub_add (difference e) (fun j => (proposalDifference e j : ℝ))
  have he := difference_error e
  have hp := proposal_difference_mass e
  simp only [Pi.sub_def] at h
  norm_num [epsilon] at he ⊢
  linarith

theorem coefficient_error :
    mass (DiskCovering.N14.Lower.Candidate.CoefficientBounds.strengthenedCoefficients weight difference (radius^2)-
      DiskCovering.N14.Lower.Candidate.CoefficientBounds.strengthenedCoefficients
        (fun e => (proposalWeight e : ℝ))
        (fun e j => (proposalDifference e j : ℝ)) proposalTarget) ≤ 1/10^12 := by
  have hw (e : Edge) : 0 ≤ weight e := by
    have h := Root.Realization.weight_positive e
    change (1:ℝ)/200 < weight e at h
    linarith
  have hs : ∑ e : Edge, weight e=1 := Root.Realization.weights_sum_fin
  have he := DiskCovering.N14.Lower.Candidate.CoefficientBounds.strengthened_coefficient_error weight
    (fun e => (proposalWeight e : ℝ)) difference
    (fun e j => (proposalDifference e j : ℝ)) radius proposalTarget epsilon
    (by decide) (by norm_num [epsilon]) (by norm_num [epsilon])
    hw hs weight_error difference_mass proposal_difference_mass difference_error
    target_bounds.1 target_bounds.2.1 target_bounds.2.2
  exact he.trans (by norm_num [epsilon])

end DiskCovering.N14.Lower.Candidate.Response

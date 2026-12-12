module

public import DiskCovering.N29.Root.System
public import DiskCovering.N29.Root.ContractionData
public import DiskCovering.Exact.Root.RationalContractionBounds
public import DiskCovering.Exact.Root.BoxCoordinateMeanValue
public import DiskCovering.Exact.Root.BoxContraction
meta import DiskCovering.N29.Root.System
meta import DiskCovering.N29.Root.ContractionData
meta import DiskCovering.Exact.Root.RationalContractionBounds
meta import DiskCovering.Exact.Root.BoxCoordinateMeanValue
meta import DiskCovering.Exact.Root.BoxContraction

@[expose] public section

/-! The Banach step uses the original ordering of the 52 equations and variables.
Only the enclosure of those equations and their coordinate derivatives is passed
to the final assembly. Invertibility, all matrix estimates, the box inclusion,
and the conversion between a zero and the 52 KKT equations are derived here. -/
namespace DiskCovering.N29.Root.Contraction

open ContractionData
open scoped BigOperators Matrix

abbrev Ix := Fin 52
abbrev QMatrix := Matrix Ix Ix ℚ
abbrev RMatrix := Matrix Ix Ix ℝ

def bArray : Array Int := preconditionerWords.decode.getD #[]
def jArray : Array Int := jacobianWords.decode.getD #[]

def bQ : QMatrix := fun i j => (bArray.getD (i.val*52+j.val) 0 : ℚ) / preconditionerScale
def jQ : QMatrix := fun i j => (jArray.getD (i.val*52+j.val) 0 : ℚ) / jacobianScale

def centerError : ℚ := (centerErrorNumerator : ℚ)/intervalScale
def jacError : ℚ := (jacobianErrorNumerator : ℚ)/intervalScale
def eta : ℚ := 1/10^70
def entryCap : ℚ := 1/10^25

def RowChecks : Prop :=
  (∀ i, ∑ j, |((1 : QMatrix) - jQ*bQ) i j| ≤ 1/4) ∧
  (∀ i : Ix, (∑ j, |bQ i j|)*centerError ≤ eta) ∧
  (∀ i j : Ix, |((1 : QMatrix) - bQ*jQ) i j| + (∑ k, |bQ i k|)*jacError ≤ entryCap)

instance : Decidable RowChecks := by unfold RowChecks; infer_instance

def checkRows : Bool := decide (bArray.size = 52^2 ∧ jArray.size = 52^2 ∧ RowChecks)
theorem actual_rows : checkRows = true := by native_decide

theorem row_checks : RowChecks := by
  have checked := actual_rows
  unfold checkRows at checked
  have h := of_decide_eq_true checked
  exact h.2.2

noncomputable section

def B : RMatrix := fun i j => (bQ i j : ℝ)
def J : RMatrix := fun i j => (jQ i j : ℝ)
def c : State := fun i => (midpoint i : ℝ)

/-- This claim uses an approximate left inverse on the opposite side to that
used for the derivative estimate. Invertibility is independent of KKT root existence. -/
theorem preconditioner_injective : Function.Injective B.mulVec := by
  have h := Exact.Root.RationalContractionBounds.row_norm_le (1-J*B) (1-jQ*bQ)
    (Exact.Root.RationalContractionBounds.residual_cast J B jQ bQ (fun _ _ => rfl) (fun _ _ => rfl))
    (1/4) (by norm_num) row_checks.1
  exact Matrix.mulVec_injective_iff_isUnit.mpr
    (Exact.Matrix.HarmonicResponse.isUnit_of_inverse_residual B J h (by norm_num))

def equations (z : State) (i : Ix) : ℝ :=
  if h : i.val < 22 then value ⟨i.val,h⟩ z - (z 29)^2
  else if h' : i.val < 51 then
    ∑ k, z (weightIndex k) * partialValue k z ⟨i.val-22,by omega⟩
  else (∑ k, z (weightIndex k))-1

theorem equations_zero_iff (z : State) : equations z = 0 ↔ IsKKT z := by
  constructor
  · intro h
    have he (i : Ix) : equations z i = 0 := congrFun h i
    refine ⟨?_,?_,?_⟩
    · intro k
      have hv := he ⟨k.val, by omega⟩
      simpa [equations, k.isLt, sub_eq_zero] using hv
    · intro j
      have hv := he ⟨j.val+22,by omega⟩
      have h1 : ¬j.val+22 < 22 := by omega
      have h2 : j.val+22 < 51 := by omega
      simpa [equations,h1,h2] using hv
    · simpa [equations,sub_eq_zero] using he 51
  · rintro ⟨h1,h2,h3⟩
    funext i
    change equations z i = 0
    unfold equations
    split
    · exact sub_eq_zero.mpr (h1 _)
    · split
      · exact h2 _
      · exact sub_eq_zero.mpr h3

theorem inBox_iff (z : State) : InBox z ↔ z ∈ Exact.Root.BoxContraction.box c (halfWidth : ℝ) := by
  constructor <;> intro h i
  · obtain ⟨hl,hu⟩ := h i
    change ((midpoint i - halfWidth : ℚ) : ℝ) ≤ z i at hl
    change z i ≤ ((midpoint i + halfWidth : ℚ) : ℝ) at hu
    push_cast at hl hu
    change |z i - (midpoint i : ℝ)| ≤ (halfWidth : ℝ)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · have hv := abs_le.mp (h i)
    change ((midpoint i - halfWidth : ℚ) : ℝ) ≤ z i ∧ z i ≤ ((midpoint i + halfWidth : ℚ) : ℝ)
    change -(halfWidth : ℝ) ≤ z i - (midpoint i : ℝ) ∧ z i - (midpoint i : ℝ) ≤ halfWidth at hv
    push_cast
    exact ⟨by linarith [hv.1],by linarith [hv.2]⟩

def jacEntry (z : State) (i j : Ix) : ℝ :=
  deriv (fun t : ℝ => equations (Function.update z j t) i) (z j)

def CenterGoal : Prop := ∀ i : Ix, |equations c i| ≤ (centerError : ℝ)
def JacobianGoal : Prop := ∀ z : State, InBox z → ∀ i j : Ix,
  HasDerivAt (fun t : ℝ => equations (Function.update z j t) i) (jacEntry z i j) (z j) ∧
    |jacEntry z i j - J i j| ≤ (jacError : ℝ)

theorem preconditioned_center (h : CenterGoal) (i : Ix) :
    |B.mulVec (equations c) i| ≤ (eta : ℝ) := by
  calc
    _ ≤ ∑ j, |B i j * equations c j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |B i j| * (centerError : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)
    _ = (∑ j, |B i j|)*(centerError : ℝ) := (Finset.sum_mul ..).symm
    _ ≤ _ := by
      unfold B
      exact_mod_cast row_checks.2.1 i

def corrected (z : State) := z - B.mulVec (equations z)

private theorem corrected_deriv {z : State} (hd : JacobianGoal) (hz : InBox z) (i j : Ix) :
    HasDerivAt (fun t : ℝ => corrected (Function.update z j t) i)
      (((1 : RMatrix) - B * Matrix.of (jacEntry z)) i j) (z j) := by
  have hfst : HasDerivAt (fun t : ℝ => Function.update z j t i)
      ((1 : RMatrix) i j) (z j) := by
    by_cases hij : i = j
    · subst i
      simpa [Matrix.one_apply] using hasDerivAt_id' (z j)
    · simpa [Function.update_of_ne hij, Matrix.one_apply, hij] using hasDerivAt_const (z j) (z i)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
    ((hd z hz k j).1).const_mul (B i k))
  simpa only [corrected, Pi.sub_apply, Matrix.mulVec, dotProduct,
    Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply] using hfst.fun_sub hsum

private theorem corrected_bound {z : State} (hd : JacobianGoal) (hz : InBox z) (i j : Ix) :
    |((1 : RMatrix) - B * Matrix.of (jacEntry z)) i j| ≤ (entryCap : ℝ) := by
  have hsplit : ((1 : RMatrix) - B * Matrix.of (jacEntry z)) i j =
      (1 - B*J) i j - ∑ k, B i k*(jacEntry z k j-J k j) := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  have herr : |∑ k, B i k*(jacEntry z k j-J k j)| ≤ (∑ k, |B i k|)*(jacError : ℝ) := by
    calc
      _ ≤ ∑ k, |B i k*(jacEntry z k j-J k j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, |B i k| * (jacError : ℝ) := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hd z hz k j).2 (abs_nonneg _)
      _ = _ := (Finset.sum_mul ..).symm
  rw [hsplit]
  calc
    _ ≤ |(1-B*J) i j| + |∑ k, B i k*(jacEntry z k j-J k j)| := abs_sub _ _
    _ ≤ |(1-B*J) i j| + (∑ k, |B i k|)*(jacError : ℝ) := add_le_add le_rfl herr
    _ ≤ _ := by
      rw [Exact.Root.RationalContractionBounds.residual_cast B J bQ jQ (fun _ _ => rfl) (fun _ _ => rfl)]
      unfold B
      exact_mod_cast row_checks.2.2 i j

theorem isolated_of_enclosures (h0 : CenterGoal) (hd : JacobianGoal) :
    ∃! z : State, InBox z ∧ IsKKT z := by
  let lo : Ix → ℝ := fun i => ((coordBox i).lo : ℝ)
  let hi : Ix → ℝ := fun i => ((coordBox i).hi : ℝ)
  have lip (x : State) (hx : x ∈ Exact.Root.BoxContraction.box c (halfWidth : ℝ))
      (y : State) (hy : y ∈ Exact.Root.BoxContraction.box c (halfWidth : ℝ)) (i : Ix) :
      |(x - B.mulVec (equations x)) i - (y-B.mulVec (equations y)) i| ≤
      (52*(entryCap : ℝ))*‖x-y‖ := by
    exact Exact.Root.BoxCoordinateMeanValue.abs_sub_le (lo := lo) (hi := hi)
      (fun z => corrected z i) (fun j z => ((1 : RMatrix)-B * Matrix.of (jacEntry z)) i j)
      (by norm_num [entryCap])
      (fun _ hz j => corrected_deriv hd hz i j) (fun _ hz j => corrected_bound hd hz i j)
      ((inBox_iff x).2 hx) ((inBox_iff y).2 hy)
  obtain ⟨x,hbox,hzero,hu⟩ := Exact.Root.BoxContraction.exists_zero_and_unique equations B c
    (halfWidth : ℝ) (eta : ℝ) (52*(entryCap : ℝ))
    (by norm_num [halfWidth]) (by norm_num [eta]) (by norm_num [entryCap])
    (by norm_num [entryCap]) (by norm_num [halfWidth,eta,entryCap])
    preconditioner_injective (preconditioned_center h0) lip
  refine ⟨x, ⟨(inBox_iff x).2 hbox, (equations_zero_iff x).1 hzero⟩, ?_⟩
  rintro y ⟨hbox',hzero'⟩
  exact hu y ((inBox_iff y).1 hbox') ((equations_zero_iff y).2 hzero')

end
end DiskCovering.N29.Root.Contraction

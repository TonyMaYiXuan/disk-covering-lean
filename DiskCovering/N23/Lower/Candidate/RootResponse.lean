module

public import DiskCovering.N23.Lower.Candidate.RootStress
public import DiskCovering.N23.Lower.Candidate.Modal
public import DiskCovering.N23.Lower.Candidate.Response
public import DiskCovering.Energy.Harmonic.HarmonicTensorBounds
meta import DiskCovering.N23.Lower.Candidate.RootStress
meta import DiskCovering.N23.Lower.Candidate.Modal
meta import DiskCovering.N23.Lower.Candidate.Response

@[expose] public section

open DiskCovering.N23.Root.Internal (radius centers)

/-! The true Dirichlet response of the positive same-root stress.
The frozen 46-by-15 rows and 46-by-46 matrix are used only as comparison
and preconditioning data.  The actual response solves the actual weighted
Laplacian, and its row error is proved from an exact rational residual.
-/
namespace DiskCovering.N23.Lower.Candidate.RootResponse
open scoped BigOperators Matrix
open Exact.Interval Exact.Matrix.HarmonicResponse Energy.Harmonic.HarmonicTensorBounds Energy.Harmonic.DirichletResponse
open DiskCovering.N23.Lower.Candidate.Network DiskCovering.N23.Lower.Candidate.ContactBounds DiskCovering.N23.Lower.Candidate.KKTCompletion
noncomputable section

def weight := DiskCovering.N23.Lower.Candidate.RootStress.exactWeight
def approximateWeight (e : Rod) : ℚ := DiskCovering.N23.Lower.Candidate.Input.weight e
def approximateResponse : Matrix Free Anchor ℚ := fun i j =>
  (DiskCovering.N23.Lower.Candidate.Modal.cell DiskCovering.N23.Lower.Candidate.ModalInput.approximateResponseNumerators i.val j.val : ℚ)/DiskCovering.N23.Lower.Candidate.Input.denominator
def inverseProposal : Matrix Free Free ℚ := fun i j =>
  (DiskCovering.N23.Lower.Candidate.Modal.cell DiskCovering.N23.Lower.Candidate.ModalInput.inversePreconditionerNumerators i.val j.val : ℚ)/DiskCovering.N23.Lower.Candidate.Input.denominator
def squaredRadiusProposal : ℚ :=
  (DiskCovering.N23.Lower.Candidate.ModalInput.approximateSquaredRadiusNumerator : ℚ)/DiskCovering.N23.Lower.Candidate.Input.denominator

def radiusBox : Bounds :=
  ⟨Root.midpointQ 0-Root.widthQ,Root.midpointQ 0+Root.widthQ⟩
def squaredRadiusBox : Bounds := mulBounds radiusBox radiusBox

theorem radiusBox_contains : Contains radiusBox radius := by
  have h := abs_le.mp (Root.exactRoot_isRoot.1 0)
  constructor <;> simp only [radiusBox,Rat.cast_sub,Rat.cast_add]
  · change (Root.midpoint 0-Root.halfWidth) ≤ Root.exactRoot 0
    linarith [h.1]
  · change Root.exactRoot 0 ≤ Root.midpoint 0+Root.halfWidth
    linarith [h.2]

theorem squaredRadiusBox_contains : Contains squaredRadiusBox (radius^2) := by
  rw [pow_two]
  exact mulBounds_contains radiusBox_contains radiusBox_contains

def multiplierBox (i : Fin 38) : Bounds :=
  ⟨DiskCovering.N23.Lower.Candidate.KKTInput.multiplierProposal i-DiskCovering.N23.Lower.Candidate.KKTInput.inverseEntryError,
    DiskCovering.N23.Lower.Candidate.KKTInput.multiplierProposal i+DiskCovering.N23.Lower.Candidate.KKTInput.inverseEntryError⟩

theorem multiplierBox_contains (i : Fin 38) : Contains (multiplierBox i) (multiplier i) := by
  have h := abs_le.mp (multiplier_error i)
  constructor <;> simp only [multiplierBox,Rat.cast_sub,Rat.cast_add] <;> linarith

def weightBox (e : Rod) : Bounds :=
  match DiskCovering.N23.Lower.Candidate.RootStress.decode e with
  | Sum.inl (f,j) => mulBounds (multiplierBox (DiskCovering.N23.Lower.Candidate.RootStress.faceIndex f)) (facePriceBox f j)
  | Sum.inr (b,j) => mulBounds (multiplierBox (DiskCovering.N23.Lower.Candidate.RootStress.outerIndex b)) (outerPriceBox b j)

theorem weightBox_contains (e : Rod) : Contains (weightBox e) (weight e) := by
  change Contains (weightBox e) (DiskCovering.N23.Lower.Candidate.RootStress.starWeight multiplier (DiskCovering.N23.Lower.Candidate.RootStress.decode e))
  unfold weightBox
  rcases DiskCovering.N23.Lower.Candidate.RootStress.decode e with ⟨f,j⟩ | ⟨b,j⟩
  · exact mulBounds_contains (multiplierBox_contains _)
      (facePrice_contains Root.exactRoot Root.exactRoot_isRoot.1 f j)
  · exact mulBounds_contains (multiplierBox_contains _)
      (outerPrice_contains Root.exactRoot Root.exactRoot_isRoot.1 b j)

def weightError : ℚ := 3/10^18
def inverseNorm : ℚ := 470
def inverseResidual : ℚ := 3/10^15
def responseResidual : ℚ := 2/10^17
def error : ℚ := 1/10^12

def Lbar : Matrix Free Free ℚ := freeLaplacian edges approximateWeight
def Fbar : Matrix Free Anchor ℚ := boundaryBlock edges approximateWeight
def L : Matrix Free Free ℝ := freeLaplacian edges weight
def F : Matrix Free Anchor ℝ := boundaryBlock edges weight
def Y : Matrix Free Free ℝ := (inverseProposal).map ((↑) : ℚ → ℝ)
def Hbar : Matrix Free Anchor ℝ := (approximateResponse).map ((↑) : ℚ → ℝ)
def response : Matrix Free Anchor ℝ := Exact.Matrix.HarmonicResponse.response L F

def dataCheck : Bool :=
  decide (∀ e : Rod, absUpper (subBounds (weightBox e) (pointBounds (approximateWeight e))) ≤ weightError) &&
  decide (∀ i : Free, ∑ j, |inverseProposal i j| ≤ inverseNorm) &&
  decide (∀ i : Free, ∑ j, |(1-inverseProposal*Lbar) i j| ≤ inverseResidual) &&
  decide (∀ i : Free, ∑ j, |(Lbar*approximateResponse+Fbar) i j| ≤ responseResidual) &&
  ((List.finRange 46).all fun i => (List.finRange 15).all fun j =>
    decide (0 ≤ approximateResponse i j)) &&
  decide (∀ i : Free, ∑ j, approximateResponse i j = 1) &&
  decide (1/32 ≤ squaredRadiusBox.lo ∧ 1/32 ≤ squaredRadiusProposal) &&
  decide (absUpper (subBounds squaredRadiusBox (pointBounds squaredRadiusProposal)) ≤ error)

theorem data_checked : dataCheck = true := by native_decide

theorem data_sound :
    (∀ e : Rod, absUpper (subBounds (weightBox e) (pointBounds (approximateWeight e))) ≤ weightError) ∧
    (∀ i : Free, ∑ j, |inverseProposal i j| ≤ inverseNorm) ∧
    (∀ i : Free, ∑ j, |(1-inverseProposal*Lbar) i j| ≤ inverseResidual) ∧
    (∀ i : Free, ∑ j, |(Lbar*approximateResponse+Fbar) i j| ≤ responseResidual) ∧
    (∀ i : Free, ∀ j : Anchor, 0 ≤ approximateResponse i j) ∧
    (∀ i : Free, ∑ j, approximateResponse i j = 1) ∧
    (1/32 ≤ squaredRadiusBox.lo ∧ 1/32 ≤ squaredRadiusProposal) ∧
    (absUpper (subBounds squaredRadiusBox (pointBounds squaredRadiusProposal)) ≤ error) := by
  simpa only [dataCheck,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,true_implies,
    decide_eq_true_eq,and_assoc] using data_checked

theorem weight_error (e : Rod) : |weight e-(approximateWeight e : ℝ)| ≤ (weightError : ℝ) := by
  have h := absUpper_sound (subBounds_contains (weightBox_contains e) (pointBounds_contains (approximateWeight e)))
  exact h.trans (by exact_mod_cast data_sound.1 e)

theorem approximate_nonneg (i : Free) (j : Anchor) : 0 ≤ approximateResponse i j :=
  data_sound.2.2.2.2.1 i j
theorem approximate_sum (i : Free) : (∑ j, approximateResponse i j) = 1 :=
  data_sound.2.2.2.2.2.1 i

theorem inverse_norm : rowNorm Y ≤ (inverseNorm : ℝ) :=
  rowNorm_ratCast_le inverseProposal (by norm_num [inverseNorm])
    data_sound.2.1

theorem Hbar_norm : rowNorm Hbar ≤ 1 := by
  apply rowNorm_le Hbar (by norm_num)
  intro i
  simp only [Hbar,Matrix.map_apply]
  have hn (j : Anchor) : (0 : ℝ) ≤ (approximateResponse i j : ℝ) := by
    exact_mod_cast approximate_nonneg i j
  simp_rw [abs_of_nonneg (hn _)]
  exact_mod_cast (approximate_sum i).le

theorem free_cast : freeLaplacian edges (fun e => (approximateWeight e : ℝ)) =
    Lbar.map ((↑) : ℚ → ℝ) := by
  ext i j
  exact congrFun (congrFun (laplacian_ratCast edges approximateWeight) (Fin.natAdd 15 i))
    (Fin.natAdd 15 j)
theorem boundary_cast : boundaryBlock edges (fun e => (approximateWeight e : ℝ)) =
    Fbar.map ((↑) : ℚ → ℝ) := by
  ext i j
  exact congrFun (congrFun (laplacian_ratCast edges approximateWeight) (Fin.natAdd 15 i))
    (Fin.castAdd 46 j)

theorem inverse_residual : rowNorm (1-Y*freeLaplacian edges (fun e => (approximateWeight e : ℝ))) ≤
    (inverseResidual : ℝ) := by
  rw [free_cast]
  have h := rowNorm_ratCast_le (1-inverseProposal*Lbar)
    (by norm_num [inverseResidual]) data_sound.2.2.1
  convert h using 1
  congr 1
  ext i j
  simp [Y,Matrix.mul_apply,Matrix.map_apply,Matrix.one_apply,apply_ite Rat.cast]

theorem response_residual : rowNorm
    (freeLaplacian edges (fun e => (approximateWeight e : ℝ))*Hbar+
      boundaryBlock edges (fun e => (approximateWeight e : ℝ))) ≤ (responseResidual : ℝ) := by
  rw [free_cast,boundary_cast]
  have h := rowNorm_ratCast_le (Lbar*approximateResponse+Fbar)
    (by norm_num [responseResidual]) data_sound.2.2.2.1
  convert h using 1
  congr 1
  ext i j
  simp [Hbar,Matrix.mul_apply,Matrix.map_apply]

theorem unit_and_error : IsUnit L ∧ rowNorm (response-Hbar) ≤ (error : ℝ) := by
  apply response_bound edges weight (fun e => (approximateWeight e : ℝ)) Y Hbar
    (weightError : ℝ) (inverseNorm : ℝ) (inverseResidual : ℝ) (responseResidual : ℝ) (error : ℝ)
    (by norm_num [weightError]) weight_error inverse_norm inverse_residual response_residual
  · norm_num [inverseResidual,inverseNorm,weightError]
  · have hm := Hbar_norm
    have hcoef : (0 : ℝ) ≤ (2*Fintype.card Rod : ℝ)*(weightError : ℝ) := by
      norm_num [weightError]
    have hs := mul_le_mul_of_nonneg_left hm hcoef
    norm_num [inverseResidual,inverseNorm,weightError,responseResidual,error] at hs ⊢
    linarith

theorem response_equation : L*response+F = 0 :=
  Exact.Matrix.HarmonicResponse.response_equation L F unit_and_error.1
theorem response_error : rowNorm (response-Hbar) ≤ (error : ℝ) := unit_and_error.2
theorem response_row_sum (i : Free) : (∑ j, response i j) = 1 :=
  Energy.Harmonic.DirichletResponse.response_row_sum edges weight response unit_and_error.1 response_equation i

def full := Energy.Harmonic.DirichletResponse.fullResponse response
def approximateFull := Energy.Harmonic.DirichletResponse.fullResponse Hbar
def difference := Energy.Harmonic.HarmonicFourier.difference edges full
def approximateDifference := Energy.Harmonic.HarmonicFourier.difference edges approximateFull

theorem full_row_error (v : Fin (15+46)) : mass (full v-approximateFull v) ≤ (error : ℝ) := by
  refine Fin.addCases ?_ ?_ v
  · intro i
    simp [full,approximateFull,fullResponse,mass,error]
  · intro i
    simp only [mass,full,approximateFull,fullResponse,Fin.addCases_right,Pi.sub_apply]
    exact (row_sum_le (response-Hbar) i).trans response_error

theorem approximateFull_mass (v : Fin (15+46)) : mass (approximateFull v) = 1 := by
  refine Fin.addCases ?_ ?_ v
  · intro i
    simp only [approximateFull,fullResponse,mass,Fin.addCases_left,apply_ite abs,
      abs_one,abs_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  · intro i
    simp only [approximateFull,fullResponse,mass,Fin.addCases_right,Hbar,Matrix.map_apply]
    have hn (j : Anchor) : (0 : ℝ) ≤ (approximateResponse i j : ℝ) := by
      exact_mod_cast approximate_nonneg i j
    simp_rw [abs_of_nonneg (hn _)]
    exact_mod_cast approximate_sum i

theorem difference_error (e : Rod) : mass (difference e-approximateDifference e) ≤ 2*(error : ℝ) := by
  have hid : difference e-approximateDifference e =
      (full (edges e).1-approximateFull (edges e).1)-
        (full (edges e).2-approximateFull (edges e).2) := by
    funext i
    simp only [difference,approximateDifference,Energy.Harmonic.HarmonicFourier.difference,Pi.sub_apply]
    ring
  rw [hid]
  exact (mass_sub_le _ _).trans (by linarith [full_row_error (edges e).1,full_row_error (edges e).2])

theorem approximateDifference_mass (e : Rod) : mass (approximateDifference e) ≤ 2 := by
  exact (mass_sub_le (approximateFull (edges e).1) (approximateFull (edges e).2)).trans_eq
    (by rw [approximateFull_mass,approximateFull_mass]; norm_num)

theorem difference_mass (e : Rod) : mass (difference e) ≤ 3 := by
  have h := mass_le_mass_sub_add (difference e) (approximateDifference e)
  have h1 := difference_error e
  have h2 := approximateDifference_mass e
  norm_num [error] at h1
  linarith

theorem difference_entry_error (e : Rod) (j : Anchor) :
    |difference e j-approximateDifference e j| ≤ 2*(error : ℝ) := by
  exact (Finset.single_le_sum (fun k _ => abs_nonneg (difference e k-approximateDifference e k))
    (Finset.mem_univ j)).trans (difference_error e)

theorem radius_square_lower : (1/32 : ℝ) ≤ radius^2 :=
  (show (1/32 : ℝ) ≤ (squaredRadiusBox.lo : ℝ) by
    have h := (Rat.cast_le (K:=ℝ)).mpr data_sound.2.2.2.2.2.2.1.1
    norm_num [Rat.cast_div] at h ⊢
    exact h).trans
      squaredRadiusBox_contains.1
theorem squaredRadiusProposal_lower : (1/32 : ℝ) ≤ (squaredRadiusProposal : ℝ) := by
  have h := (Rat.cast_le (K:=ℝ)).mpr data_sound.2.2.2.2.2.2.1.2
  norm_num [Rat.cast_div] at h ⊢
  exact h
theorem radius_square_error : |radius^2-(squaredRadiusProposal : ℝ)| ≤ (error : ℝ) := by
  exact (absUpper_sound (subBounds_contains squaredRadiusBox_contains
    (pointBounds_contains squaredRadiusProposal))).trans (by
      exact_mod_cast data_sound.2.2.2.2.2.2.2)

end
end DiskCovering.N23.Lower.Candidate.RootResponse

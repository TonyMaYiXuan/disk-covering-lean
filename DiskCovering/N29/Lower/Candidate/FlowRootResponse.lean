module

public import DiskCovering.N29.Lower.Candidate.FlowRootWeights
public import DiskCovering.Energy.Harmonic.DirichletResponse
public import DiskCovering.Exact.Certificate.FiniteTable
meta import DiskCovering.N29.Lower.Candidate.FlowRootWeights
meta import DiskCovering.Energy.Harmonic.DirichletResponse

@[expose] public section

/-! True Dirichlet response for the 106 same-root masses. The generic block
matrix convention puts anchors first. The permutation is applied to both
ends of each physical rod and inverted on the placement. -/
namespace DiskCovering.N29.Lower.Candidate.FlowRoot
open Energy.Graph (divergence scalarDivergence weightedForce)
open DiskCovering.N29.Lower.Candidate.FlowVariance DiskCovering.N29.Lower.Candidate.FlowRootData
open scoped BigOperators Matrix
abbrev Free := Fin 53
abbrev Anchor := Fin 17
abbrev Node := Fin 70
abbrev SquareQ := Matrix Free Free ℚ
abbrev RectQ := Matrix Free Anchor ℚ
abbrev SquareR := Matrix Free Free ℝ
abbrev RectR := Matrix Free Anchor ℝ

def reorder (i : Node) : Fin (17+53) :=
  if h : i.val < 53 then ⟨17+i.val,by omega⟩ else ⟨i.val-53,by omega⟩

def restore (i : Fin (17+53)) : Node :=
  if h : i.val < 17 then ⟨53+i.val,by omega⟩ else ⟨i.val-17,by omega⟩

theorem node_equivalence : (∀ i, restore (reorder i) = i) ∧ (∀ i, reorder (restore i) = i) := by
  decide +kernel

def edges (e : Edge) : Fin (17+53) × Fin (17+53) :=
  (reorder (edge e).1,reorder (edge e).2)

def responseWords : Array Int := DiskCovering.N29.Lower.Candidate.FlowBlockData.responseWords.decode.getD #[]
def inverseWords : Array Int := inversePayload.decode.getD #[]

def tQ : RectQ := fun i j => (responseWords.getD (i.val*17+j.val) 0 : ℚ)/2^64
def yQ : SquareQ := fun i j => (inverseWords.getD (i.val*53+j.val) 0 : ℚ)/inverseScale
def aTable := Exact.Certificate.FiniteTable.materialize (Energy.Harmonic.DirichletResponse.freeLaplacian (a:=17) (f:=53)
  edges roundedWeight)
def fTable := Exact.Certificate.FiniteTable.materialize (Energy.Harmonic.DirichletResponse.boundaryBlock (a:=17) (f:=53)
  edges roundedWeight)
def aQ : SquareQ := aTable.get
def fQ : RectQ := fTable.get

def respError : ℚ := 1/10^12
def invError : ℚ := 1/10^15
def eqError : ℚ := 1/10^18

def Checks : Prop :=
  inverseWords.size = 53*53 ∧ responseWords.size = 53*17 ∧
  (∀ i, (∑ j, |yQ i j|) ≤ (inverseRowCap : ℚ)) ∧
  (∀ i, ∑ j, |((1 : SquareQ)-yQ*aQ) i j| ≤ invError) ∧
  (∀ i, ∑ j, |(aQ*tQ+fQ) i j| ≤ eqError) ∧
  (∀ i, ∑ j, |tQ i j| = 1) ∧ (∀ e, 0 ≤ roundedWeight e) ∧
  (∑ e, roundedWeight e) = 1 ∧ (∀ i j, 0 ≤ tQ i j)

instance : Decidable Checks := by
  letI : Decidable (∀ (i : Free) (j : Anchor), 0 ≤ tQ i j) :=
    @Nat.decidableForallFin 53 _ (fun i => Nat.decidableForallFin (fun j : Anchor => 0 ≤ tQ i j))
  unfold Checks
  infer_instance
theorem actual_response : decide Checks = true := by native_decide

noncomputable section

def Tbar : RectR := tQ.map ((↑):ℚ → ℝ)
def Y : SquareR := yQ.map ((↑):ℚ → ℝ)
def wbar (e : Edge) : ℝ := roundedWeight e
def trueA : SquareR := Energy.Harmonic.DirichletResponse.freeLaplacian edges mass
def trueF : RectR := Energy.Harmonic.DirichletResponse.boundaryBlock edges mass
def response : RectR := Exact.Matrix.HarmonicResponse.response trueA trueF

private theorem free_cast : Energy.Harmonic.DirichletResponse.freeLaplacian (a:=17) (f:=53) edges wbar =
    aQ.map ((↑):ℚ → ℝ) := by
  funext i j
  change Energy.Harmonic.DirichletResponse.laplacian edges wbar _ _ = _
  rw [show Energy.Harmonic.DirichletResponse.laplacian edges wbar =
      (Energy.Harmonic.DirichletResponse.laplacian edges roundedWeight).map ((↑):ℚ → ℝ) from
        Energy.Harmonic.DirichletResponse.laplacian_ratCast edges roundedWeight]
  change ((Energy.Harmonic.DirichletResponse.freeLaplacian edges roundedWeight i j : ℚ) : ℝ) = (aQ i j : ℝ)
  exact congrArg (fun A : Free → Free → ℚ => (A i j : ℝ))
    (Exact.Certificate.FiniteTable.materialize_get (Energy.Harmonic.DirichletResponse.freeLaplacian edges roundedWeight)).symm

private theorem bdry_cast : Energy.Harmonic.DirichletResponse.boundaryBlock (a:=17) (f:=53) edges wbar =
    fQ.map ((↑):ℚ → ℝ) := by
  funext i j
  change Energy.Harmonic.DirichletResponse.laplacian edges wbar _ _ = _
  rw [show Energy.Harmonic.DirichletResponse.laplacian edges wbar =
      (Energy.Harmonic.DirichletResponse.laplacian edges roundedWeight).map ((↑):ℚ → ℝ) from
        Energy.Harmonic.DirichletResponse.laplacian_ratCast edges roundedWeight]
  change ((Energy.Harmonic.DirichletResponse.boundaryBlock edges roundedWeight i j : ℚ) : ℝ) = (fQ i j : ℝ)
  exact congrArg (fun A : Free → Anchor → ℚ => (A i j : ℝ))
    (Exact.Certificate.FiniteTable.materialize_get (Energy.Harmonic.DirichletResponse.boundaryBlock edges roundedWeight)).symm

theorem rounded_norm : Exact.Matrix.HarmonicResponse.rowNorm Tbar ≤ 1 := by
  have hc : Checks := of_decide_eq_true actual_response
  have hb := Energy.Harmonic.DirichletResponse.rowNorm_ratCast_le tQ (b := (1 : ℚ)) (by norm_num)
    (fun i => (hc.2.2.2.2.2.1 i).le)
  simpa only [Tbar, Rat.cast_one] using hb

theorem true_response_bound : IsUnit trueA ∧ Exact.Matrix.HarmonicResponse.rowNorm (response-Tbar) ≤ (respError:ℝ) := by
  obtain ⟨_,_,hy,ha,hf,_,_,_,_⟩ := (of_decide_eq_true actual_response : Checks)
  have y := Energy.Harmonic.DirichletResponse.rowNorm_ratCast_le yQ (b:=(inverseRowCap:ℚ))
    (Nat.cast_nonneg _) hy
  have a := Energy.Harmonic.DirichletResponse.rowNorm_ratCast_le ((1:SquareQ)-yQ*aQ) (b:=invError)
    (by norm_num [invError]) ha
  have f := Energy.Harmonic.DirichletResponse.rowNorm_ratCast_le (aQ*tQ+fQ) (b:=eqError)
    (by norm_num [eqError]) hf
  have ae : 1-Y*Energy.Harmonic.DirichletResponse.freeLaplacian (a:=17) (f:=53) edges wbar =
      ((1:SquareQ)-yQ*aQ).map ((↑):ℚ → ℝ) := by
    rw [free_cast]
    ext i j
    exact Exact.Root.RationalContractionBounds.residual_cast _ _ yQ aQ (fun _ _ => rfl) (fun _ _ => rfl) i j
  have fe : Energy.Harmonic.DirichletResponse.freeLaplacian (a:=17) (f:=53) edges wbar*Tbar+
      Energy.Harmonic.DirichletResponse.boundaryBlock edges wbar = (aQ*tQ+fQ).map ((↑):ℚ → ℝ) := by
    rw [free_cast,bdry_cast]
    ext i j
    simp [Tbar,Matrix.mul_apply,Matrix.add_apply,Matrix.map_apply]
  apply Energy.Harmonic.DirichletResponse.response_bound edges mass wbar Y Tbar
    (weightError : ℝ) (inverseRowCap : ℝ) (invError:ℝ) (eqError:ℝ) (respError:ℝ)
  · norm_num [weightError]
  · exact fun e => (mass_positive_close e).2
  · simpa [Y] using y
  · simpa only [ae] using a
  · simpa only [fe] using f
  · norm_num [invError,weightError,inverseRowCap]
  · have t := rounded_norm
    norm_num [invError,weightError,eqError,respError,inverseRowCap]; linarith only [t]

theorem true_equation : trueA*response+trueF=0 :=
  Exact.Matrix.HarmonicResponse.response_equation trueA trueF true_response_bound.1

def trueFull (v : Node) (j : Anchor) : ℝ := Energy.Harmonic.DirichletResponse.fullResponse response (reorder v) j

def roundedFull (v : Node) (j : Anchor) : ℝ := Energy.Harmonic.DirichletResponse.fullResponse Tbar (reorder v) j

def trueDiff (e : Edge) (j : Anchor) := trueFull (edge e).1 j-trueFull (edge e).2 j
def roundedDiff (e : Edge) (j : Anchor) := roundedFull (edge e).1 j-roundedFull (edge e).2 j

def nodeNumerator (v : Node) (j : Anchor) : Int :=
  if v.val < 53 then responseWords.getD (v.val*17+j.val) 0
  else if v.val=53+j.val then 2^64 else 0

def edgeNumerator (e : Edge) (j : Anchor) : Int :=
  nodeNumerator (edge e).1 j - nodeNumerator (edge e).2 j

theorem rounded_full_numerator (v : Node) (j : Anchor) :
    roundedFull v j = (nodeNumerator v j : ℝ)/(2^64:ℝ) := by
  by_cases h : v.val < 53
  · let i : Free := ⟨v.val,h⟩
    have hv : reorder v = Fin.natAdd 17 i := by apply Fin.ext; simp [reorder,h,i]
    rw [roundedFull, hv, Energy.Harmonic.DirichletResponse.fullResponse, Fin.addCases_right]
    simp only [Tbar, tQ, Matrix.map_apply, nodeNumerator, ite_eq_left h, i, Rat.cast_div,
      Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]
  · let i : Anchor := ⟨v.val-53,by omega⟩
    have hv : reorder v = Fin.castAdd 53 i := by apply Fin.ext; simp [reorder,h,i]
    have hij : i=j ↔ v.val=53+j.val := by
      change (⟨v.val-53,_⟩ : Fin 17)=j ↔ _
      rw [Fin.ext_iff]; simp only; omega
    simp [roundedFull,hv,Energy.Harmonic.DirichletResponse.fullResponse,nodeNumerator,h,hij]; split_ifs <;> norm_num

theorem rounded_diff_numerator (e : Edge) (j : Anchor) :
    roundedDiff e j = (edgeNumerator e j : ℝ)/(2^64:ℝ) := by
  simp only [roundedDiff,rounded_full_numerator,edgeNumerator,Int.cast_sub,sub_div]
theorem full_row_error (v : Node) : ∑ j, |trueFull v j-roundedFull v j| ≤ (respError:ℝ) := by
  by_cases h : v.val < 53
  · let i : Free := ⟨v.val,h⟩
    have hv : reorder v = Fin.natAdd 17 i := by apply Fin.ext; simp [reorder,h,i]
    simpa only [trueFull,roundedFull,hv,Energy.Harmonic.DirichletResponse.fullResponse,Fin.addCases_right,
      Matrix.sub_apply] using (Exact.Matrix.HarmonicResponse.row_sum_le (response-Tbar) i).trans true_response_bound.2
  · let i : Anchor := ⟨v.val-53,by omega⟩
    have hv : reorder v = Fin.castAdd 53 i := by apply Fin.ext; simp [reorder,h,i]
    simp [trueFull,roundedFull,hv,Energy.Harmonic.DirichletResponse.fullResponse,respError]

theorem rod_response_error (e : Edge) : ∑ j, |trueDiff e j-roundedDiff e j| ≤ 2*(respError:ℝ) := by
  let u := (edge e).1
  let v := (edge e).2
  calc
    _ ≤ ∑ j, (|trueFull u j-roundedFull u j|+|trueFull v j-roundedFull v j|) := by
      apply Finset.sum_le_sum
      intro j _
      have hid : trueDiff e j-roundedDiff e j =
          (trueFull u j-roundedFull u j)-(trueFull v j-roundedFull v j) := by
        dsimp [u,v,trueDiff,roundedDiff]; ring
      rw [hid]
      exact abs_sub _ _
    _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith [full_row_error u,full_row_error v]

def physicalHarmonic (θ : Anchor → ℝ) (v : Node) : Point :=
  Energy.Harmonic.DirichletResponse.realization response θ (reorder v)

theorem physical_anchor (θ : Anchor → ℝ) (i : Anchor) :
    physicalHarmonic θ ⟨53+i.val,by omega⟩ = (Real.cos (θ i),Real.sin (θ i)) := by
  have h : reorder ⟨53+i.val,by omega⟩ = Fin.castAdd 53 i := by
    apply Fin.ext
    have hnot : ¬53+i.val < 53 := by omega
    simp [reorder, hnot]
  rw [physicalHarmonic,h]
  exact Energy.Harmonic.DirichletResponse.realization_anchor _ _ _

theorem physical_free_equation (θ : Anchor → ℝ) (v : Free) :
    divergence (fun e => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges mass (Energy.Harmonic.DirichletResponse.realization response θ)) (Fin.natAdd 17 v) = (0,0) :=
  Energy.Harmonic.DirichletResponse.response_balance edges mass response true_equation θ v

/-- The balance obtained on the Dirichlet block is precisely the divergence on
the original numbered network, including the original orientation of each rod. -/
theorem free_balance (θ : Anchor → ℝ) (v : Node) (hv : v ∉ anchors) :
    divergence (fun e => (edge e).1) (fun e => (edge e).2)
      (weightedForce edge mass (physicalHarmonic θ)) v = (0,0) := by
  have hf : v.val < 53 := by simpa [anchors] using hv
  let i : Free := ⟨v.val,hf⟩
  have eq : reorder v = Fin.natAdd 17 i := by apply Fin.ext; simp [reorder,hf,i]
  have inj : Function.Injective reorder := Function.LeftInverse.injective node_equivalence.1
  have h := physical_free_equation θ i
  rw [← eq] at h
  simpa only [edges,physicalHarmonic,divergence,scalarDivergence,weightedForce,
    inj.eq_iff] using h

end
end DiskCovering.N29.Lower.Candidate.FlowRoot

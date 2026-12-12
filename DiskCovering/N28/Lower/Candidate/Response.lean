module

public import DiskCovering.N28.Lower.Candidate.RootNetwork
public import DiskCovering.N28.Lower.Candidate.ResponseData
public import DiskCovering.Energy.Harmonic.DirichletResponse
public import DiskCovering.Exact.Certificate.FiniteTable
meta import DiskCovering.N28.Lower.Candidate.RootNetwork
meta import DiskCovering.N28.Lower.Candidate.ResponseData
meta import DiskCovering.Energy.Harmonic.DirichletResponse

@[expose] public section

/-! The 55 free vertices retain their original order. Only the boundary/free
interface is permuted for the shared Dirichlet theorem. The inverse matrix
and two dyadic responses are proposals, checked by residuals. -/
namespace DiskCovering.N28.Lower.Candidate.Response
open Geometry.Basic (length vsub)
open DiskCovering.Energy.Harmonic (targetVarianceGap)
open DiskCovering.Energy.Graph (divergence scalarDivergence weightedForce)
open scoped BigOperators Matrix
open DiskCovering.Energy.Harmonic.DirichletResponse
open DiskCovering.N28.Root

def index (v : Fin 71) : Fin (16+55) :=
  if h : v.val < 55 then ⟨16+v.val,by omega⟩ else ⟨v.val-55,by omega⟩

private def restore (v : Fin (16+55)) : Fin 71 :=
  if h : v.val < 16 then ⟨55+v.val,by omega⟩ else ⟨v.val-16,by omega⟩

private theorem index_inj : Function.Injective index :=
  Function.LeftInverse.injective (show ∀ v, restore (index v) = v by decide +kernel)

def endpoints (e : Fin 113) := (index (rods e).1,index (rods e).2)

private theorem weight_hi_check : ∀ e : Fin 113,
    fits inputBox (weightExpr e) ⟨weightHiQ e-1/10^44,weightHiQ e+1/10^44⟩ = true := by
  native_decide

theorem weight_error (e : Fin 113) : |criticalWeight e-(weightHiQ e : ℝ)| ≤ 1/10^44 := by
  obtain ⟨hl,hr⟩ := (fits_sound exactRoot_isRoot.1 (weight_hi_check e)).2
  change ((weightHiQ e - 1/10^44 : ℚ) : ℝ) ≤ criticalWeight e at hl
  change criticalWeight e ≤ ((weightHiQ e + 1/10^44 : ℚ) : ℝ) at hr
  push_cast at hl hr
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private def aTable :=
  Exact.Certificate.FiniteTable.materialize (freeLaplacian (a:=16) (f:=55) endpoints weightHiQ)

private def fTable :=
  Exact.Certificate.FiniteTable.materialize (boundaryBlock (a:=16) (f:=55) endpoints weightHiQ)

private def aQ : Matrix (Fin 55) (Fin 55) ℚ := aTable.get
private def fQ : Matrix (Fin 55) (Fin 16) ℚ := fTable.get

private theorem residuals_check :
    (∀ i, ∑ j, |inverseQ i j| ≤ 100000) ∧
    (∀ i, ∑ j, |((1:Matrix (Fin 55) (Fin 55) ℚ)-inverseQ*aQ) i j| ≤ 1/10^6) ∧
    (∀ i, ∑ j, |(aQ*preciseQ+fQ) i j| ≤ 1/10^45) ∧
    (∀ i, ∑ j, |preciseQ i j| ≤ 2) ∧
    (∀ i, ∑ j, |(preciseQ-responseQ) i j| ≤ 1/10^22) ∧
    (∀ e, |weightHiQ e-weightDyadicQ e| ≤ 1/10^22) := by native_decide

noncomputable section

def exactMatrix := Exact.Matrix.HarmonicResponse.response
  (freeLaplacian (a:=16) (f:=55) endpoints criticalWeight)
  (boundaryBlock (a:=16) (f:=55) endpoints criticalWeight)

private theorem cast_A : freeLaplacian (a:=16) (f:=55) endpoints (fun e => (weightHiQ e : ℝ)) =
    aQ.map ((↑) : ℚ → ℝ) := by
  funext i j
  change laplacian endpoints (fun e => (weightHiQ e : ℝ)) _ _ = _
  rw [laplacian_ratCast]
  change ((freeLaplacian endpoints weightHiQ i j : ℚ) : ℝ) = (aQ i j : ℝ)
  exact congrArg (fun M : Fin 55 → Fin 55 → ℚ => (M i j : ℝ))
    (Exact.Certificate.FiniteTable.materialize_get (freeLaplacian endpoints weightHiQ)).symm

private theorem cast_F : boundaryBlock (a:=16) (f:=55) endpoints (fun e => (weightHiQ e : ℝ)) =
    fQ.map ((↑) : ℚ → ℝ) := by
  funext i j
  change laplacian endpoints (fun e => (weightHiQ e : ℝ)) _ _ = _
  rw [laplacian_ratCast]
  change ((boundaryBlock endpoints weightHiQ i j : ℚ) : ℝ) = (fQ i j : ℝ)
  exact congrArg (fun M : Fin 55 → Fin 16 → ℚ => (M i j : ℝ))
    (Exact.Certificate.FiniteTable.materialize_get (boundaryBlock endpoints weightHiQ)).symm

theorem precise_error : IsUnit (freeLaplacian (a:=16) (f:=55) endpoints criticalWeight) ∧
    Exact.Matrix.HarmonicResponse.rowNorm (exactMatrix-preciseQ.map ((↑) : ℚ → ℝ)) ≤ 1/10^34 := by
  obtain ⟨hy,hi,ht,hp,_,_⟩ := residuals_check
  have hyR := rowNorm_ratCast_le inverseQ (by norm_num : (0:ℚ) ≤ 100000) hy
  have hpR := rowNorm_ratCast_le preciseQ (by norm_num : (0:ℚ) ≤ 2) hp
  have hiR := rowNorm_ratCast_le _ (by norm_num : (0:ℚ) ≤ 1/10^6) hi
  have htR := rowNorm_ratCast_le _ (by norm_num : (0:ℚ) ≤ 1/10^45) ht
  have hA : (1:Matrix (Fin 55) (Fin 55) ℝ) - inverseQ.map ((↑):ℚ → ℝ) *
      freeLaplacian (a:=16) (f:=55) endpoints (fun e => (weightHiQ e : ℝ)) =
      ((1:Matrix (Fin 55) (Fin 55) ℚ)-inverseQ*aQ).map ((↑):ℚ → ℝ) := by
    rw [cast_A]
    ext i j
    simp [Matrix.map_apply,Matrix.sub_apply,Matrix.mul_apply,Matrix.one_apply]
    split_ifs <;> norm_num
  have hT : freeLaplacian (a:=16) (f:=55) endpoints (fun e => (weightHiQ e : ℝ)) *
      preciseQ.map ((↑):ℚ → ℝ) +
      boundaryBlock (a:=16) (f:=55) endpoints (fun e => (weightHiQ e : ℝ)) =
      (aQ*preciseQ+fQ).map ((↑):ℚ → ℝ) := by
    rw [cast_A,cast_F]
    ext i j
    simp [Matrix.map_apply,Matrix.add_apply,Matrix.mul_apply]
  apply response_bound endpoints criticalWeight (fun e => (weightHiQ e : ℝ))
    (inverseQ.map ((↑):ℚ → ℝ)) (preciseQ.map ((↑):ℚ → ℝ))
    (1/10^44) 100000 (1/10^6) (1/10^45) (1/10^34) (by norm_num) weight_error
  · simpa using hyR
  · rw [hA]
    simpa using hiR
  · rw [hT]
    simpa using htR
  · norm_num
  · norm_num at hpR ⊢
    linarith only [hpR]

theorem dyadic_error : Exact.Matrix.HarmonicResponse.rowNorm (exactMatrix-responseQ.map ((↑):ℚ → ℝ)) ≤ 2/10^22 := by
  have hq := rowNorm_ratCast_le _ (by norm_num : (0:ℚ) ≤ 1/10^22) residuals_check.2.2.2.2.1
  have he : preciseQ.map ((↑):ℚ → ℝ)-responseQ.map ((↑):ℚ → ℝ) =
      (preciseQ-responseQ).map ((↑):ℚ → ℝ) := by ext i j; simp [Matrix.map_apply]
  have identity : exactMatrix-responseQ.map ((↑):ℚ → ℝ) =
      (exactMatrix-preciseQ.map ((↑):ℚ → ℝ)) +
      (preciseQ.map ((↑):ℚ → ℝ)-responseQ.map ((↑):ℚ → ℝ)) := by abel
  rw [identity]
  refine (Exact.Matrix.HarmonicResponse.rowNorm_add _ _).trans ?_
  rw [he]
  have hp := precise_error.2
  push_cast at hq
  linarith

theorem equation : freeLaplacian (a:=16) (f:=55) endpoints criticalWeight * exactMatrix +
    boundaryBlock (a:=16) (f:=55) endpoints criticalWeight = 0 :=
  Exact.Matrix.HarmonicResponse.response_equation _ _ precise_error.1

theorem row_sum (i : Fin 55) : ∑ j, exactMatrix i j = 1 :=
  response_row_sum endpoints criticalWeight exactMatrix precise_error.1 equation i

def harmonicNodes (θ : Fin 16 → ℝ) (v : Fin 71) := realization exactMatrix θ (index v)

theorem free_balance (θ : Fin 16 → ℝ) (v : Fin 71) (hv : v ∉ boundaryNodes) :
    divergence (fun e => (rods e).1) (fun e => (rods e).2)
      (weightedForce rods criticalWeight (harmonicNodes θ)) v = (0,0) := by
  have hlt : v.val < 55 := by simpa [boundaryNodes] using hv
  let i : Fin 55 := ⟨v.val,hlt⟩
  have hin : index v = Fin.natAdd 16 i := by apply Fin.ext; simp [index,i,hlt]
  have h := response_balance endpoints criticalWeight exactMatrix equation θ i
  rw [← hin] at h
  simpa only [divergence,scalarDivergence,weightedForce,endpoints,harmonicNodes,index_inj.eq_iff] using h

theorem competitor_lower (z : Fin 71 → Point) (θ : Fin 16 → ℝ) (ρ : ℝ)
    (hanchors : ∀ v ∈ boundaryNodes, harmonicNodes θ v = z v)
    (hbudget : ∀ e, (length (vsub (harmonicNodes θ (rods e).1)
      (harmonicNodes θ (rods e).2)))^2 ≤ (239/100 : ℝ)*radius^2)
    (hvariance : 0 ≤ targetVarianceGap rods criticalWeight (harmonicNodes θ) radius (2/25))
    (hrods : ∀ e, length (vsub (z (rods e).1) (z (rods e).2)) ≤ ρ) : radius ≤ ρ :=
  realized_radius_le criticalWeight _ z radius_pos weight_positive weight_sum hanchors
    (free_balance θ) hbudget hvariance hrods

end
end DiskCovering.N28.Lower.Candidate.Response

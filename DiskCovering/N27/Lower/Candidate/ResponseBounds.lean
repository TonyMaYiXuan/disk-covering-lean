module

public import DiskCovering.N27.Lower.Candidate.Blocks.Bundle02
meta import DiskCovering.N27.Lower.Candidate.Blocks.Bundle02
public import DiskCovering.N27.Lower.Candidate.ResponseBudgetCheck
meta import DiskCovering.N27.Lower.Candidate.ResponseBudgetCheck
public import DiskCovering.N27.Lower.Candidate.Bundle01
meta import DiskCovering.N27.Lower.Candidate.Bundle01

@[expose] public section

/-! Binding the rational response certificate to the exact real 93-rod
stress.  The inverse proposal is used only through its checked residual.
The real response solves the real matrix equation exactly.  All 105
conductances are enclosed from that same matrix and those same weights. -/
namespace DiskCovering.N27.Lower.Candidate.ResponseBounds
open Blocks.ResponseBounds (coefficient_check)
open scoped BigOperators Matrix
open Exact.Interval Blocks.ResponseData DiskCovering.N27.Lower.Candidate.ResponseData
noncomputable section

def weight : Rod → ℝ := DiskCovering.N27.Lower.Candidate.ActualStress.weight Root.exactRoot Root.exactRoot_isRoot

def matrix : DiskCovering.N27.Lower.Candidate.Response.ResponseMatrix :=
  Exact.Matrix.HarmonicResponse.response
    (DiskCovering.Energy.Harmonic.DirichletResponse.freeLaplacian DiskCovering.N27.Lower.Candidate.Response.indexedEndpoints weight)
    (DiskCovering.Energy.Harmonic.DirichletResponse.boundaryBlock DiskCovering.N27.Lower.Candidate.Response.indexedEndpoints weight)

def kappa (e : Fin 105) : ℝ :=
  DiskCovering.N27.Lower.Candidate.Response.kappa weight matrix (DiskCovering.N27.Lower.Candidate.MinorantData.pairs e).left (DiskCovering.N27.Lower.Candidate.MinorantData.pairs e).right

theorem weight_positive (e : Rod) : 0 < weight e :=
  DiskCovering.N27.Lower.Candidate.ActualStress.positive Root.exactRoot Root.exactRoot_isRoot e

theorem weight_normalized : ∑ e, weight e = 1 :=
  DiskCovering.N27.Lower.Candidate.ActualStress.normalized Root.exactRoot Root.exactRoot_isRoot

theorem weight_enclosed (e : Rod) : Contains (DiskCovering.N27.Lower.Candidate.ActualStress.weightBounds e) (weight e) :=
  DiskCovering.N27.Lower.Candidate.ActualStress.weight_enclosed Root.exactRoot Root.exactRoot_isRoot e

theorem weight_close (e : Rod) : |weight e-(weightMid e : ℝ)| ≤ (delta : ℝ) := by
  have h := weight_enclosed e
  have hq := weight_check e
  have hl : (weightMid e : ℝ)-delta ≤ (DiskCovering.N27.Lower.Candidate.ActualStress.weightBounds e).lo := by
    exact_mod_cast hq.1
  have hu : ((DiskCovering.N27.Lower.Candidate.ActualStress.weightBounds e).hi : ℝ) ≤ weightMid e+delta := by
    exact_mod_cast hq.2
  exact _root_.abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

theorem aBar_cast :
    DiskCovering.Energy.Harmonic.DirichletResponse.freeLaplacian DiskCovering.N27.Lower.Candidate.Response.indexedEndpoints
      (fun e => (weightMid e : ℝ)) = aBar.map ((↑) : ℚ → ℝ) := by
  ext i j
  exact congrFun (congrFun
    (DiskCovering.Energy.Harmonic.DirichletResponse.laplacian_ratCast DiskCovering.N27.Lower.Candidate.Response.indexedEndpoints weightMid)
    (Fin.natAdd 15 i)) (Fin.natAdd 15 j)

theorem fBar_cast :
    DiskCovering.Energy.Harmonic.DirichletResponse.boundaryBlock DiskCovering.N27.Lower.Candidate.Response.indexedEndpoints
      (fun e => (weightMid e : ℝ)) = fBar.map ((↑) : ℚ → ℝ) := by
  ext i j
  exact congrFun (congrFun
    (DiskCovering.Energy.Harmonic.DirichletResponse.laplacian_ratCast DiskCovering.N27.Lower.Candidate.Response.indexedEndpoints weightMid)
    (Fin.natAdd 15 i)) (Fin.castAdd 48 j)

theorem inverse_residual_cast :
    (1 : Matrix (Fin 48) (Fin 48) ℝ) - inverseProposal.map ((↑) : ℚ → ℝ) *
      DiskCovering.Energy.Harmonic.DirichletResponse.freeLaplacian DiskCovering.N27.Lower.Candidate.Response.indexedEndpoints
        (fun e => (weightMid e : ℝ)) =
      ((1 : Matrix (Fin 48) (Fin 48) ℚ) - inverseProposal*aBar).map ((↑) : ℚ → ℝ) := by
  rw [aBar_cast]
  ext i j
  by_cases hij : i = j <;>
    simp [Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply,
      Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, hij]

theorem response_residual_cast :
    DiskCovering.Energy.Harmonic.DirichletResponse.freeLaplacian DiskCovering.N27.Lower.Candidate.Response.indexedEndpoints
        (fun e => (weightMid e : ℝ)) * responseProposal.map ((↑) : ℚ → ℝ) +
      DiskCovering.Energy.Harmonic.DirichletResponse.boundaryBlock DiskCovering.N27.Lower.Candidate.Response.indexedEndpoints
        (fun e => (weightMid e : ℝ)) =
      (aBar*responseProposal+fBar).map ((↑) : ℚ → ℝ) := by
  rw [aBar_cast, fBar_cast]
  ext i j
  simp [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply,
    Rat.cast_add, Rat.cast_sum, Rat.cast_mul]

/-- A residual estimate proves nonsingularity; it is not an assumed
inverse identity or an overlapping interval asserted to be zero. -/
theorem nonsingular_and_error : DiskCovering.N27.Lower.Candidate.Response.Nonsingular weight ∧
    Exact.Matrix.HarmonicResponse.rowNorm (matrix-responseProposal.map ((↑) : ℚ → ℝ)) ≤
      (epsilon : ℝ) := by
  have budget := budget_check
  unfold budgetCheck at budget
  obtain ⟨hδ,hy,hA,hT,hp,_,hη,hbudget⟩ := budget
  have inverseRows := inverse_check
  have responseRows := response_check
  unfold inverseCheck at inverseRows
  unfold responseCheck at responseRows
  have hyR := DiskCovering.Energy.Harmonic.DirichletResponse.rowNorm_ratCast_le inverseProposal hy
    (fun i => (inverseRows i).1)
  have hAR := DiskCovering.Energy.Harmonic.DirichletResponse.rowNorm_ratCast_le
    ((1 : Matrix (Fin 48) (Fin 48) ℚ)-inverseProposal*aBar) hA
    (fun i => (inverseRows i).2)
  have hTR := DiskCovering.Energy.Harmonic.DirichletResponse.rowNorm_ratCast_le
    (aBar*responseProposal+fBar) hT (fun i => (responseRows i).2)
  have hpR := DiskCovering.Energy.Harmonic.DirichletResponse.rowNorm_ratCast_le responseProposal hp
    (fun i => (responseRows i).1)
  rw [← inverse_residual_cast] at hAR
  rw [← response_residual_cast] at hTR
  have hηR : (inverseResidual : ℝ)+inverseBound*(186*delta) < 1 := by
    exact_mod_cast hη
  have hbudgetR : (inverseBound : ℝ)/(1-(inverseResidual+inverseBound*(186*delta))) *
      (responseResidual+186*delta*proposalBound+186*delta) ≤ epsilon := by
    exact_mod_cast hbudget
  have hδR : (0 : ℝ) ≤ delta := by exact_mod_cast hδ
  have hy0 : (0 : ℝ) ≤ inverseBound := by exact_mod_cast hy
  have hfactor : (0 : ℝ) ≤
      inverseBound/(1-(inverseResidual+inverseBound*(186*delta))) :=
    div_nonneg hy0 (by linarith only [hηR])
  have hb : (inverseBound : ℝ)/(1-(inverseResidual+inverseBound*(186*delta))) *
      (responseResidual+186*delta*
        Exact.Matrix.HarmonicResponse.rowNorm (responseProposal.map ((↑) : ℚ → ℝ))+186*delta)
      ≤ epsilon := by
    apply le_trans _ hbudgetR
    apply mul_le_mul_of_nonneg_left _ hfactor
    exact add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hpR (mul_nonneg (by norm_num) hδR))) le_rfl
  have hcard : (2 : ℝ) * (Fintype.card Rod : ℝ) = 186 := by
    rw [DiskCovering.N27.Lower.Candidate.rod_card]
    norm_num
  exact DiskCovering.Energy.Harmonic.DirichletResponse.response_bound (a := 15) (f := 48) DiskCovering.N27.Lower.Candidate.Response.indexedEndpoints weight
    (fun e => (weightMid e : ℝ)) (inverseProposal.map ((↑) : ℚ → ℝ))
    (responseProposal.map ((↑) : ℚ → ℝ)) delta inverseBound inverseResidual
    responseResidual epsilon hδR weight_close hyR hAR hTR
    (by simpa only [hcard] using hηR)
    (by simpa only [hcard] using hb)

theorem nonsingular : DiskCovering.N27.Lower.Candidate.Response.Nonsingular weight := nonsingular_and_error.1

theorem equation : DiskCovering.N27.Lower.Candidate.Response.Equation weight matrix :=
  Exact.Matrix.HarmonicResponse.response_equation _ _ nonsingular

theorem response_enclosed (i : Fin 48) (j : Fin 15) :
    Contains (responseBox i j) (matrix i j) := by
  have h := (Exact.Matrix.HarmonicResponse.entry_abs_le
    (matrix-responseProposal.map ((↑) : ℚ → ℝ)) i j).trans nonsingular_and_error.2
  have h' : |matrix i j-(responseProposal i j : ℝ)| ≤ (epsilon : ℝ) := h
  rcases _root_.abs_le.mp h' with ⟨hl,hu⟩
  constructor <;> simp only [responseBox, Rat.cast_sub, Rat.cast_add] <;> linarith

theorem full_enclosed (v : Fin 63) (j : Fin 15) :
    Contains (fullBox v j) (DiskCovering.N27.Lower.Candidate.Response.fullResponse matrix v j) := by
  refine Fin.addCases (m := 15) (n := 48) ?_ ?_ v
  · intro i
    by_cases hij : i = j <;>
      simpa [fullBox, DiskCovering.N27.Lower.Candidate.Response.fullResponse, DiskCovering.Energy.Harmonic.DirichletResponse.fullResponse, hij]
        using (pointBounds_contains (if i = j then (1 : ℚ) else 0))
  · intro i
    simpa [fullBox, DiskCovering.N27.Lower.Candidate.Response.fullResponse, DiskCovering.Energy.Harmonic.DirichletResponse.fullResponse]
      using response_enclosed i j

theorem difference_enclosed (e : Rod) (i : Fin 15) :
    Contains (differenceBox e i) (DiskCovering.N27.Lower.Candidate.Response.difference matrix e i) :=
  subBounds_contains (full_enclosed _ _) (full_enclosed _ _)

theorem gramTerm_enclosed (e : Rod) (i j : Fin 15) :
    Contains (gramTermBox e i j)
      (weight e*DiskCovering.N27.Lower.Candidate.Response.difference matrix e i*DiskCovering.N27.Lower.Candidate.Response.difference matrix e j) :=
  mulBounds_contains
    (mulBounds_contains (weight_enclosed e) (difference_enclosed e i))
    (difference_enclosed e j)

theorem kappa_enclosed (i j : Fin 15) :
    Contains (kappaBox i j) (DiskCovering.N27.Lower.Candidate.Response.kappa weight matrix i j) := by
  constructor
  · change ((-(∑ e, (gramTermBox e i j).hi) : ℚ) : ℝ) ≤
      -(∑ e, weight e*DiskCovering.N27.Lower.Candidate.Response.difference matrix e i*DiskCovering.N27.Lower.Candidate.Response.difference matrix e j)
    simp only [Rat.cast_neg, Rat.cast_sum]
    exact neg_le_neg (Finset.sum_le_sum (fun e _ => (gramTerm_enclosed e i j).2))
  · change -(∑ e, weight e*DiskCovering.N27.Lower.Candidate.Response.difference matrix e i*DiskCovering.N27.Lower.Candidate.Response.difference matrix e j) ≤
      ((-(∑ e, (gramTermBox e i j).lo) : ℚ) : ℝ)
    simp only [Rat.cast_neg, Rat.cast_sum]
    exact neg_le_neg (Finset.sum_le_sum (fun e _ => (gramTerm_enclosed e i j).1))

end

theorem pair_binding : DiskCovering.N27.Lower.Candidate.Response.Matches DiskCovering.N27.Lower.Candidate.MinorantData.pairs := by native_decide

noncomputable section

theorem actual_kappa_enclosed (e : Fin 105) :
    ((DiskCovering.N27.Lower.Candidate.MinorantData.pairs e).kLo : ℝ) ≤ kappa e ∧
      kappa e ≤ ((DiskCovering.N27.Lower.Candidate.MinorantData.pairs e).kHi : ℝ) :=
  Exact.Interval.subset (coefficient_check e) (kappa_enclosed _ _)

end
end DiskCovering.N27.Lower.Candidate.ResponseBounds

module

public import DiskCovering.N24.Lower.Candidate.Weights
public import DiskCovering.N24.Lower.Candidate.AnchoredPaths

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate
open Energy.Graph (scalarDivergence sum_scalarDivergence_mul)
open scoped BigOperators Matrix
open Energy.Harmonic.DirichletResponse
noncomputable section

def groundMatrix : Matrix (Fin 43) (Fin 43) ℝ :=
  freeLaplacian (a:=15) (f:=43) edges criticalWeight

def groundExtension (x : Fin 43 → ℝ) : Vertex → ℝ := Fin.addCases (fun _ => 0) x

/-- Zero Dirichlet work implies equality across every positive-weight physical rod. -/
theorem ground_kernel (x : Fin 43 → ℝ) (hx : groundMatrix.mulVec x = 0) : x = 0 := by
  let z := groundExtension x
  let u := fun e : Rod => (edges e).1
  let v := fun e : Rod => (edges e).2
  let f := fun e : Rod => criticalWeight e * (z (u e)-z (v e))
  have hz (i : Anchor) : z (Fin.castAdd 43 i) = 0 := by simp [z,groundExtension]
  have hbal (i : Fin 43) : scalarDivergence u v f (Fin.natAdd 15 i) = 0 := by
    change scalarDivergence (fun e => (edges e).1) (fun e => (edges e).2)
      (fun e => criticalWeight e*(z (edges e).1-z (edges e).2)) (Fin.natAdd 15 i) = _
    rw [←laplacian_action]
    rw [Fin.sum_univ_add]
    simpa [z,groundExtension,groundMatrix,freeLaplacian,Matrix.mulVec,dotProduct] using congrFun hx i
  have hw := sum_scalarDivergence_mul u v f z
  have hl (i : Vertex) : scalarDivergence u v f i*z i = 0 := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [hz,mul_zero]
    · rw [hbal,zero_mul]
  simp only [hl,Finset.sum_const_zero] at hw
  have he : (∑ e, criticalWeight e * (z (u e)-z (v e))^2) = 0 := by
    simpa [f,pow_two,mul_assoc] using hw.symm
  have diff (e : Rod) := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ (Finset.univ : Finset Rod)) => mul_nonneg (weight_positive j).le (sq_nonneg _))).mp he
      e (Finset.mem_univ _)
  have same (e : Rod) : z (edges e).1 = z (edges e).2 := by
    have h := (mul_eq_zero.mp (diff e)).resolve_left (weight_positive e).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)
  funext i
  simpa [z,groundExtension] using anchored_constant z 0 same hz i

theorem groundMatrix_isUnit : IsUnit groundMatrix := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y hxy
  apply sub_eq_zero.mp
  apply ground_kernel
  rw [Matrix.mulVec_sub,hxy,sub_self]

def exactResponse : Matrix (Fin 43) Anchor ℝ :=
  Exact.Matrix.HarmonicResponse.response groundMatrix (boundaryBlock edges criticalWeight)

theorem response_equation :
    freeLaplacian edges criticalWeight * exactResponse + boundaryBlock edges criticalWeight = 0 :=
  Exact.Matrix.HarmonicResponse.response_equation _ _ groundMatrix_isUnit

theorem response_sum (i : Fin 43) : ∑ j, exactResponse i j = 1 :=
  Energy.Harmonic.DirichletResponse.response_row_sum edges criticalWeight exactResponse groundMatrix_isUnit response_equation i

end
end DiskCovering.N24.Lower.Candidate

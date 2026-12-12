module

public import DiskCovering.Energy.Harmonic.DirichletResponse

@[expose] public section

/-! Scaling all edge weights preserves a Dirichlet response equation. -/

namespace DiskCovering.N6.Lower.Energy.DirichletResponse
open DiskCovering.Energy.Harmonic.DirichletResponse (boundaryBlock freeLaplacian laplacian)
open scoped BigOperators Matrix
noncomputable section

theorem normalize_matrix_balance {a f : ℕ} {E : Type*} [Fintype E]
    (edges : E → Fin (a+f) × Fin (a+f))
    (w : E → ℝ) (M : Matrix (Fin f) (Fin a) ℝ) (t : ℝ)
    (h : freeLaplacian edges w * M + boundaryBlock edges w = 0) :
    freeLaplacian edges (fun e => w e / t) * M +
      boundaryBlock edges (fun e => w e / t) = 0 := by
  classical
  have hA (i j : Fin f) :
      freeLaplacian edges (fun e => w e / t) i j =
      (1/t) * freeLaplacian edges w i j := by
    simp only [freeLaplacian, laplacian, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    ring
  have hB (i : Fin f) (j : Fin a) :
      boundaryBlock edges (fun e => w e / t) i j =
      (1/t) * boundaryBlock edges w i j := by
    simp only [boundaryBlock, laplacian, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    ring
  ext i j
  have hraw := congrFun (congrFun h i) j
  change (∑ k, freeLaplacian edges w i k*M k j) +
    boundaryBlock edges w i j = 0 at hraw
  change (∑ k, freeLaplacian edges (fun e => w e / t) i k*M k j) +
    boundaryBlock edges (fun e => w e / t) i j = 0
  simp_rw [hA,hB]
  calc
    _ = (1/t) * ((∑ k, freeLaplacian edges w i k*M k j) +
          boundaryBlock edges w i j) := by
      rw [mul_add,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = 0 := by rw [hraw]; ring

end
end DiskCovering.N6.Lower.Energy.DirichletResponse

module

public import DiskCovering.Energy.Simplex.QuarticSimplex

@[expose] public section

namespace DiskCovering.N6.Lower.Energy.QuarticSimplex
open DiskCovering.Energy.Simplex.QuarticSimplex (monomial polar)

open scoped BigOperators

/-- Relabeling the positions bijects the subsets in each polarized degree. -/
theorem polar_comp_perm {I : Type*} [Fintype I] {d : ℕ}
    (z : I → ℝ) (coefficient : Fin (d + 1) → ℝ) (t : Fin d → I)
    (σ : Equiv.Perm (Fin d)) :
    polar z coefficient (t ∘ σ) = polar z coefficient t := by
  unfold polar
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  let subsets := (Finset.univ : Finset (Fin d)).powersetCard k.val
  calc
    ∑ s ∈ subsets, monomial z s (t ∘ σ) =
        ∑ s ∈ subsets, monomial z (s.map σ.toEmbedding) t := by
      apply Finset.sum_congr rfl
      intro s _
      simp only [monomial, Finset.prod_map, Equiv.coe_toEmbedding, Function.comp_apply]
    _ = ∑ s ∈ subsets.map (Finset.mapEmbedding σ.toEmbedding).toEmbedding,
        monomial z s t := by
      rw [Finset.sum_map]
      rfl
    _ = _ := by
      dsimp only [subsets]
      rw [← Finset.powersetCard_map, Finset.map_univ_equiv]

end DiskCovering.N6.Lower.Energy.QuarticSimplex

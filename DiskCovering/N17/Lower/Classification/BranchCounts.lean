module

public import DiskCovering.N17.Lower.Classification.SmallCycles

@[expose] public section

/-! The three real boundary/interior branches and the supported
Hamiltonian cycle are consequences of an arbitrary strict competitor.
The remaining kernel and collar classification starts from this theorem.
-/

namespace DiskCovering.N17.Lower.Classification
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi
open Geometry.Basic.AngleIncrement
open scoped BigOperators

noncomputable section

namespace SupportedCycle
open Geometry.Basic (length)

variable {ρ : ℝ} {G : PreparedCover ρ} (S : SupportedCycle G)

theorem length_ge_four : 4 ≤ S.cycle.length := by
  have hthree := S.length_ge_three
  have hne : S.cycle.length ≠ 3 := by
    intro heq
    exact S.excludes_of_capacity (S.toLocal.capacity_of_length (Or.inl heq))
  omega

theorem length_ge_five (hB : G.boundary.count ≤ 12) : 5 ≤ S.cycle.length := by
  have hfour := S.length_ge_four
  have hne : S.cycle.length ≠ 4 := by
    intro heq
    exact S.excludes_of_capacity (S.toLocal.capacity_of_length (Or.inr (Or.inl ⟨heq, hB⟩)))
  omega

theorem length_ge_six (hB : G.boundary.count ≤ 11) : 6 ≤ S.cycle.length := by
  have hfive := S.length_ge_five (by omega)
  have hne : S.cycle.length ≠ 5 := by
    intro heq
    exact S.excludes_of_capacity (S.toLocal.capacity_of_length (Or.inr (Or.inr ⟨heq, hB⟩)))
  omega

end SupportedCycle

namespace PreparedCover

variable {ρ : ℝ} (G : PreparedCover ρ)

theorem inner_count_ge_four : 4 ≤ G.innerCount := by
  obtain ⟨S⟩ := G.supported_cycle_exists
  exact S.length_ge_four.trans S.length_le_inner

theorem boundary_count_le_thirteen : G.boundaryCount ≤ 13 := by
  have hs := G.counts_sum
  have hi := G.inner_count_ge_four
  omega

theorem branch_counts :
    (G.boundaryCount = 11 ∧ G.innerCount = 6) ∨
    (G.boundaryCount = 12 ∧ G.innerCount = 5) ∨
    (G.boundaryCount = 13 ∧ G.innerCount = 4) := by
  have hlo := G.boundary_count_ge_eleven
  have hhi := G.boundary_count_le_thirteen
  have hs := G.counts_sum
  omega

end PreparedCover

namespace SupportedCycle
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

variable {ρ : ℝ} {G : PreparedCover ρ} (S : SupportedCycle G)

/-- The actual simple supported cycle uses every inner site.  This is a
conclusion of the small-cycle exclusions, with no Hamiltonicity premise. -/
theorem length_eq_inner : S.cycle.length = G.innerCount := by
  have hle := S.length_le_inner
  rcases G.branch_counts with ⟨hB, hI⟩ | ⟨hB, hI⟩ | ⟨hB, hI⟩
  · have hlo := S.length_ge_six (by change G.boundaryCount ≤ 11; omega)
    omega
  · have hlo := S.length_ge_five (by change G.boundaryCount ≤ 12; omega)
    omega
  · have hlo := S.length_ge_four
    omega

theorem all_inner_sites (i : Fin 17) (hi : G.InnerSite i) :
    ∃ j : Fin S.cycle.length, S.cycle.vertex j = i := by
  classical
  let visited : Finset (Fin 17) := Finset.univ.image S.cycle.vertex
  let inner : Finset (Fin 17) := (unitBoundaryCells G.centers)ᶜ
  have hsub : visited ⊆ inner := by
    intro j hj
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_compl.mpr (S.vertex_inner k)
  have hv : visited.card = S.cycle.length := by
    simp [visited, Finset.card_image_of_injective _ S.cycle.vertex_injective]
  have hin : inner.card = G.innerCount := by
    dsimp [inner]
    rw [Finset.card_compl]
    simp only [Fintype.card_fin]
    rw [← G.boundary.count_eq_boundary_card]
    rfl
  have heq : visited = inner := Finset.eq_of_subset_of_card_le hsub (by
    rw [hv, hin, S.length_eq_inner])
  have him : i ∈ visited := by
    rw [heq]
    exact Finset.mem_compl.mpr hi
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp him
  exact ⟨j, hj⟩

end SupportedCycle
end
end DiskCovering.N17.Lower.Classification

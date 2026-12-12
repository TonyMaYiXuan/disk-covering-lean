module

public import DiskCovering.Energy.Analytic.GapSimplex

@[expose] public section

/-!
Exact transportation of a shared arc budget into the deficit coordinates
used in the finite energy certificates.  A selected owner is counted once
in the same finite set on both sides; no copy of its arc resource is made.
-/

namespace DiskCovering.Energy.Graph.GapSimplex
open Analytic.GapSimplex (coordinate coordinate_sum gap_reconstruct)

open scoped BigOperators

theorem selected_gap_reconstruct {n : ℕ} (cap σ : ℝ) (g : Fin n → ℝ)
    (hσ : 0 < σ) (selected : Finset (Fin n)) :
    (∑ i ∈ selected, g i) = (selected.card : ℝ)*cap-
      σ*(∑ i ∈ selected, coordinate cap σ g i) := by
  calc
    _ = ∑ i ∈ selected, (cap-σ*coordinate cap σ g i) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact gap_reconstruct cap σ g hσ i
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp

/-- The physical selected-arc upper budget becomes a lower budget on the
same deficit coordinates, including cases where the resulting threshold is
negative. -/
theorem selected_resource {n : ℕ} (cap σ budget : ℝ) (g : Fin n → ℝ)
    (hσ : 0 < σ) (selected : Finset (Fin n))
    (hresource : (∑ i ∈ selected, g i) ≤ budget) :
    ((selected.card : ℝ)*cap-budget)/σ ≤
      ∑ i ∈ selected, coordinate cap σ g i := by
  apply (div_le_iff₀ hσ).2
  have hid := selected_gap_reconstruct cap σ g hσ selected
  nlinarith

/-- The affine facet stored in an exact certificate has the stated physical
meaning on a closed simplex. -/
theorem selected_facet_identity {n : ℕ} (selected : Finset (Fin n))
    (threshold : ℝ) (x : Fin n → ℝ) (hsum : ∑ i, x i=1) :
    (∑ i, ((if i ∈ selected then 1 else 0)-threshold)*x i) =
      (∑ i ∈ selected, x i)-threshold := by
  classical
  simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hsum, mul_one]
  simp

theorem selected_resource_facet {n : ℕ} (cap σ budget : ℝ) (g : Fin n → ℝ)
    (hσ : 0 < σ) (hdef : σ=(n : ℝ)*cap-1) (hsum : ∑ i, g i=1)
    (selected : Finset (Fin n)) (hresource : (∑ i ∈ selected, g i) ≤ budget) :
    0 ≤ ∑ i, ((if i ∈ selected then 1 else 0)-
      ((selected.card : ℝ)*cap-budget)/σ)*coordinate cap σ g i := by
  rw [selected_facet_identity selected _ _ (coordinate_sum cap 1 σ g hσ hdef hsum)]
  exact sub_nonneg.mpr (selected_resource cap σ budget g hσ selected hresource)

/-- Nonnegativity of the *actual* arcs is an independent checked facet.
It is not inferred merely from nonnegative deficit coordinates. -/
theorem arc_nonnegative_facet {n : ℕ} (cap σ : ℝ) (g : Fin n → ℝ)
    (hσ : 0 < σ) (hlower : ∀ i, 0 ≤ g i) (i : Fin n) :
    0 ≤ cap-σ*coordinate cap σ g i := by
  rw [← gap_reconstruct cap σ g hσ i]
  exact hlower i

end DiskCovering.Energy.Graph.GapSimplex

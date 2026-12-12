module

public import DiskCovering.N17.Lower.Classification.BranchExclusion
public import DiskCovering.N17.Lower.Classification.B13Boundary
public import DiskCovering.N17.Lower.Classification.CaseCover

@[expose] public section

/-! Global lower bound for every actual seventeen-disk cover.

The strict competitor is normalized with a retained real covering margin.
All three boundary counts come from its actual Voronoi geometry.  Each
branch constructs its own original-node realization before applying the
finite certificate.  No symmetric-competitor or supplied-classification
hypothesis occurs in the resulting lower bound.
-/

namespace DiskCovering.N17.Lower.Classification
open DiskCovering.Proof (NoStrictCover lower_bound_of_no_strict_cover)

theorem boundary_case_impossible (ρ : ℝ) (k : Fin 3) (M : SupportedCover ρ)
    (hM : BoundaryRealization ρ k M) : False := by
  obtain ⟨G, S⟩ := M
  have hB := hM.1
  fin_cases k
  · exact G.eleven_excluded S hB
  · exact G.twelve_excluded S hB
  · exact G.bare_excluded S (Or.inr hB) (G.outerEdgesAreBoundary_thirteen S hB)

theorem prepared_cover_impossible (ρ : ℝ) (G : PreparedCover ρ) : False := by
  obtain ⟨k, S, hM⟩ := prepared_cover_enters_branch ρ G
  exact boundary_case_impossible ρ k ⟨G, S⟩ hM

/-- Every strict competitor for the original covering problem yields an
excluded prepared cover. -/
theorem no_strict_cover : NoStrictCover 17 radius :=
  actual_case_cover.no_strict_cover fun ρ k M _ hM => boundary_case_impossible ρ k M hM

theorem global_lower : ∀ r, feasible 17 r → radius ≤ r :=
  fun _ hfeasible => lower_bound_of_no_strict_cover no_strict_cover hfeasible

end DiskCovering.N17.Lower.Classification

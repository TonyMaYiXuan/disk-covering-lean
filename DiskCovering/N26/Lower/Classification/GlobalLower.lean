module

public import DiskCovering.N26.Lower.Classification.CandidateMap
public import DiskCovering.N26.Lower.Classification.CaseCover

@[expose] public section

namespace DiskCovering.N26.Lower.Classification
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Proof (NoStrictCover)

/-- Each branch receives the same honest normalized diagram as the
    classification. The non-candidate sixteen-owner case keeps the complement
    of the physical source map with both cyclic orientations. -/
structure BranchBounds (R : ℝ) : Prop where
  fourteen : ∀ D : RadialStrictVoronoiCover 26 R, D.m = 26 → D.B = 14 → False
  fifteen : ∀ D : RadialStrictVoronoiCover 26 R, D.m = 26 → D.B = 15 → False
  sixteenResidual : ∀ D : RadialStrictVoronoiCover 26 R, D.m = 26 → D.B = 16 →
    ¬ Nonempty (CandidateMap D) → False
  sixteenCandidate : ∀ (D : RadialStrictVoronoiCover 26 R) (_ : CandidateMap D), R ≤ D.rho
  seventeen : ∀ D : RadialStrictVoronoiCover 26 R, D.m = 26 → D.B = 17 → False

theorem no_strict_cover_of_branches {R : ℝ} (hR : R ≤ workingUpper)
    (small : NoStrictCover 25 workingUpper) (bounds : BranchBounds R) : NoStrictCover 26 R := by
  apply (case_cover hR small).no_strict_cover
  intro ρ k D _ realized
  obtain ⟨_, hk, hm⟩ := realized
  cases k with
  | fourteen => exact bounds.fourteen D hm hk
  | fifteen => exact bounds.fifteen D hm hk
  | sixteen =>
      by_cases h : Nonempty (CandidateMap D)
      · obtain ⟨T⟩ := h
        exact (not_le_of_gt D.rho_lt) (bounds.sixteenCandidate D T)
      · exact bounds.sixteenResidual D hm hk h
  | seventeen => exact bounds.seventeen D hm hk

end DiskCovering.N26.Lower.Classification

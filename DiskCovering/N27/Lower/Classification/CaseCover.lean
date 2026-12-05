module

public import DiskCovering.N27.Lower.Classification.ParentReduction
public import DiskCovering.Proof.CaseCover

@[expose] public section

namespace DiskCovering.N27.Classification

theorem actual_case_cover {R : ℝ} (hR : R ≤ upperRadius) :
    StrictCaseCover 27 R (ParentRealization R) := by
  intro centers r hcover hstrict
  obtain ⟨C, hslack, hparent⟩ := strict_cover_enters_parent hcover hstrict hR
  exact ⟨C.coveringRadius, ⟨C.interfaceCounts, hparent⟩, C,
    hslack, C.below_candidate, rfl, rfl⟩

theorem no_strict_cover_of_parent_exclusion {R : ℝ} (hR : R ≤ upperRadius)
    (exclude : ∀ p ∈ parents, ∀ C : ActualCompetitor R, C.interfaceCounts = p → False) :
    NoStrictCover 27 R :=
  (actual_case_cover hR).no_strict_cover
    (fun _ p C _ hreal => exclude p.val p.property C hreal.2)

end DiskCovering.N27.Classification

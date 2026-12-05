module

public import DiskCovering.N16.Lower.Residual.Forest.Semantics
public import DiskCovering.N16.Lower.Classification.CaseRealization
public import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.N16.Lower.Residual.Forest.LeafBridge
public import DiskCovering.N16.Lower.Residual.Forest.LeafCertificate

@[expose] public section

namespace DiskCovering.N16.Residual.Forest

open DiskCovering.N16.Classification
noncomputable section

/-- Assemble semantic exclusion for any finite forest whose leaves carry
their own tightened box and force record. The existential is per leaf
occurrence, so callers do not need a global tag-to-record table or a
uniqueness proof for tags. -/
theorem case_leaf_exclusion_of_assembly_data {k : Fin 176}
    {root : ClosedBox (Classification.Input.caseBoundary k)}
    (forest : BoxForest (Classification.Input.caseBoundary k) root)
    (hdata : forest.ForallLeaves (fun _ raw =>
      ∃ (box : ClosedBox (Classification.Input.caseBoundary k)) (cert : ForceCertificate),
        LeafCertificateFacts k box cert ∧
          raw.DifferenceRefines box (caseDifferenceMatrix k))) :
    forest.ForallLeaves (fun _ raw =>
      ∀ (u : Fin 16 → ℝ) (z : ℕ → Point) (ρ : ℝ),
        CaseRealization k u z ρ →
        raw.Contains (caseBoundaryRestriction k u) →
        ρ ≤ (Classification.Input.forceUpper : ℝ) → False) := by
  apply forest.forallLeaves_mono hdata
  intro tag raw hleaf u z ρ hcase hraw hρ
  rcases hleaf with ⟨box, cert, hfacts, hcontract⟩
  have hbox := ClosedBox.contains_of_differenceRefines hcontract hraw
    (case_boundary_difference_bounds k u hcase.2.1)
  exact force_leaf_excludes_of_semantic_data k cert hfacts.valid box
    hfacts.boundary hfacts.rods
    (fun u' z' ρ' hcase' hbox' => hfacts.cap_semantics u' z' ρ' hcase' hbox')
    u z ρ hρ hcase hbox

end
end DiskCovering.N16.Residual.Forest

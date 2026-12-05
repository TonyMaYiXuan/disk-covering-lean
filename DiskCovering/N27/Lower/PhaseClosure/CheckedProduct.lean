module

public import DiskCovering.N27.Lower.ClassifiedLower
public import DiskCovering.N27.Lower.PhaseClosure.CompactProductData
public import DiskCovering.N27.Lower.PhaseClosure.ProductNetwork
public import DiskCovering.Proof.BranchRefutation

@[expose] public section

/-! The original forest row and its actual realization enter the same
checked certificate interface for all four phase parents. -/
namespace DiskCovering.N27.PhaseClosure.CheckedProduct

open Classification ClassifiedLower UnitDiskVoronoi ActualFiniteNetwork CompactProductData

set_option maxRecDepth 10000

/-- A checked row is interpreted using one canonical physical frame. Its
word, central key and ordered outer choices determine the full product. -/
structure ActualInput {R : ℝ} {n I count : ℕ} (hs : (n + 1) + I = 27)
    (cores : Fin count → Fin I → Fin I → Bool)
    (domain : Nat → ProductCertificate.Domain) (C : ActualCompetitor R) (row : Forest) where
  frame : ActualCanonicalParent.Data C
  original : row.original = frame.A.f.index.val
  ownerCount : C.ownerCycle.count = n + 1
  flip : Bool
  key : Fin count
  options : Fin frame.word.length → Nat
  optionsValid : validOptions frame.word options = true
  coreBinding : ∀ a b, cores key a b = true ↔ VoronoiAdjacent C.centers
    (physical frame flip (innerLabel hs a)) (physical frame flip (innerLabel hs b))
  outerBinding : ActualCanonicalOuter.mapFaces (physical frame flip)
      (outerFaces (n + 1) frame.word options) = (ActualOuterData.outerFaces C frame.D frame.L).image Subtype.val
  domainBinding : domain row.original = (ProductNetwork.context hs cores frame.word).domain

/-- Every branch supplies an original checked row and its physical realization.
The common consumer extracts that row's gate and interprets its exits. -/
theorem excluded {n I count : ℕ} (p : ParentDomain) (hp : p ∈ phaseParents)
    (hs : (n + 1) + I = 27) (cores : Fin count → Fin I → Fin I → Bool)
    (hcores : ProductNetwork.coreCheck hs cores = true)
    (exits : Array Nat) (domain : Nat → ProductCertificate.Domain) (family : Family (n + 1))
    (checked : family.check exits domain = true)
    (exitSound : ∀ i : Fin exits.size, FiniteDispatch.Excluded
      (GraphBitset.target (fun j : Fin (n + 1) => CanonicalOII.label j.val) exits[i.val]))
    (source : ∀ {R : ℝ} (C : ActualCompetitor R), Goals.InParent C p →
      ∃ row ∈ family.forests.toList, Nonempty (ActualInput hs cores domain C row)) :
    Goals.Excluded p := by
  intro R C hparent
  let branch : BranchRefutation.Domain Case (Model R) := fun _ k _ => k.val = p
  let inInput (cert : Family (n + 1)) (row : Forest) := row ∈ cert.forests.toList
  let realized (ρ : ℝ) (_ : Case) (D : Model R ρ) (row : Forest) :=
    D.coveringRadius = ρ ∧ Nonempty (ActualInput hs cores domain D row)
  have binds : BranchRefutation.Binds R (Realizes R) branch inInput realized family := by
    intro ρ k D _ hreal hcase
    have hD : Goals.InParent D p := (Goals.inParent_iff_counts D p).mpr (hreal.2.trans hcase)
    obtain ⟨row, hrow, input⟩ := source D hD
    exact ⟨row, hrow, hreal.1, input⟩
  have sound : BranchRefutation.Sound R (fun cert => cert.check exits domain)
      inInput realized (fun _ _ _ _ => False) := by
    intro cert hcert ρ k D row _ hrow hreal
    obtain ⟨input⟩ := hreal.2
    have hcheck : row.check exits cert.leaves
        (fun _ => (ProductNetwork.context hs cores input.frame.word).domain) = true := by
      have gate := List.all_eq_true.mp hcert row hrow
      simpa only [Forest.check, input.domainBinding] using gate
    obtain ⟨hnodes, hroot⟩ := Bool.and_eq_true_iff.mp hcheck
    exact ProductNetwork.actual_closed input.frame input.ownerCount hs input.flip cores hcores
      input.frame.word input.key input.options input.optionsValid input.coreBinding input.outerBinding
      exits cert.leaves row.nodes row.root hnodes hroot exitSound
  exact BranchRefutation.excludes_of_checked binds sound checked C.coveringRadius
    ⟨p, phaseParents_subset hp⟩ C C.below_candidate ⟨rfl, hparent⟩ rfl

end DiskCovering.N27.PhaseClosure.CheckedProduct

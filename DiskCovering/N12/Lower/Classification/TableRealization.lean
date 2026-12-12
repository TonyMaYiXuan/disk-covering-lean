module

public import DiskCovering.N12.Lower.Classification.CensusInterface
public import DiskCovering.N12.Lower.Classification.OrbitRealization
public import DiskCovering.N12.Lower.Classification.LegalTransport
public import DiskCovering.N12.Lower.Classification.Actual
public import DiskCovering.Proof.CaseCover

@[expose] public section

/-! From an actual competing cover to its original table row and its
transported placement at the same prepared radius. -/

namespace DiskCovering.N12.Lower.Classification.Metric
open DiskCovering.N12.Lower.Energy.Metric (CatalogEntry Face familyTable)
open Geometry.Basic (length)



/-- The original six tables carry their actual representative-legality checks. -/
def TablesLegal : Prop :=
  ∀ f : Family, (familyTable f).all
    (fun e => legalCheck f.boundary f.interior e.faces) = true

theorem family_entry_legal_of_checked (hl : TablesLegal) (f : Family) (e : CatalogEntry)
    (he : e ∈ familyTable f) : LegalDisk f.boundary f.interior e.faces :=
  legalCheck_sound ((List.all_eq_true.mp (hl f)) e he)

/-- The actual placement in the labels of its certified table representative. -/
structure TableRealization (r : ℝ) where
  family : Family
  entry : CatalogEntry
  physical : Realization family.boundary family.interior entry.faces r

def TableBranchRealization (r : ℝ) (key : Family × ℕ) (model : TableRealization r) : Prop :=
  model.family = key.1 ∧ (familyTable key.1)[key.2]? = some model.entry

/-- Transport the same geometric realization into the selected table
representative, keeping the representative's original family and row number. -/
theorem realization_in_table_orbit_of_checked (hl : TablesLegal) (f : Family) {fs : List Face} {r : ℝ}
    (hlegal : LegalDisk f.boundary f.interior fs)
    (R : Realization f.boundary f.interior fs r)
    (hoccurs : ∃ (k : ℕ) (e : CatalogEntry), (familyTable f)[k]? = some e ∧
      stateCode f.boundary f.interior fs ∈ orbitCodes f.boundary f.interior e.faces) :
    ∃ (k : ℕ) (model : TableRealization r), TableBranchRealization r (f,k) model := by
  obtain ⟨k,e,he,ho⟩ := hoccurs
  have hentry := family_entry_legal_of_checked hl f e (List.mem_of_getElem? he)
  have hlen : fs.length = e.faces.length := by
    have h1 := hlegal.euler_faces
    have h2 := hentry.euler_faces
    omega
  obtain ⟨R'⟩ := realization_of_orbit f R hentry.sorted_faces hlen ho
  exact ⟨k, ⟨f,e,R'⟩, rfl, he⟩

end DiskCovering.N12.Lower.Classification.Metric

namespace DiskCovering.N12.Lower.Classification
open Root (radius radius_lt_four_elevenths)
open DiskCovering.Proof (StrictCaseCover)

open DiskCovering.N12.Lower.Energy.Metric DiskCovering.N12.Lower.Energy.Inputs.Metric DiskCovering.N12.Lower.Classification.Metric

theorem actual_competitor_table_realization_of_checked (hl : TablesLegal) (complete : Classification.CensusGoal)
    (D : ActualCompetitor) :
    ∃ (k : ℕ) (model : TableRealization D.ρ), TableBranchRealization D.ρ (D.family,k) model := by
  have hlegal := D.faceRows_legal radius_lt_four_elevenths.le
  have hlegal' : LegalDisk D.family.boundary D.family.interior D.faceRows := by
    rw [D.family_boundary,D.family_interior]
    exact hlegal
  have R : Realization D.family.boundary D.family.interior D.faceRows D.ρ := by
    rw [D.family_boundary,D.family_interior]
    exact D.realization
  exact realization_in_table_orbit_of_checked hl D.family hlegal' R (complete D.family D.faceRows hlegal')

theorem actual_case_cover_of_census_of_checked (hl : TablesLegal) (complete : Classification.CensusGoal) :
    StrictCaseCover 12 radius TableBranchRealization := by
  intro centers r hc hr
  obtain ⟨D, hrD⟩ := strict_cover_actualCompetitor hc hr
  obtain ⟨k, model, hmodel⟩ := actual_competitor_table_realization_of_checked hl complete D
  exact ⟨D.ρ, (D.family,k), model, hrD, D.below_target, hmodel⟩

end DiskCovering.N12.Lower.Classification

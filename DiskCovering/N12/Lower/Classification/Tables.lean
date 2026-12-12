module

public import DiskCovering.N12.Lower.Classification.Dispatch
public import DiskCovering.N12.Lower.Classification.OrbitCertificates
public import DiskCovering.N12.Lower.Residual.ActualData
public import DiskCovering.N12.Lower.Energy.Certificates
public import DiskCovering.N12.Lower.Energy.Catalog9_1
public import DiskCovering.N12.Lower.Energy.Catalog9_2
public import DiskCovering.N12.Lower.Energy.Catalog9_3
public import DiskCovering.N12.Lower.Energy.Catalog10_1
public import DiskCovering.N12.Lower.Energy.Catalog10_2
public import DiskCovering.N12.Lower.Energy.Catalog11_1

@[expose] public section

/-! Actual finite providers for the original six-table lower-bound dispatch.
The parameterized mathematical chain is verified in `Lower/Dispatch`. -/

namespace DiskCovering.N12.Lower.Classification.Metric
open DiskCovering.N12.Lower.Energy.Metric (CatalogEntry Face catalog10_1_bound catalog10_2_bound catalog11_1_bound catalog9_1_bound catalog9_2_bound catalog9_3_bound entryCheck familyTable metricCertificates_checked)
open Classification.Metric (TableBranchRealization TableRealization family_entry_legal_of_checked realization_in_table_orbit_of_checked)
open DiskCovering.N12.Lower.Energy.Certificates.Metric (metricCertificates)
open Root (radius squaredThreshold)
open Classification.OrbitCertificates DiskCovering.N12.Lower.Classification
noncomputable section

theorem familyTable_legal (f : Family) :
    (familyTable f).all (fun e => legalCheck f.boundary f.interior e.faces) = true := by
  cases f <;> dsimp only [familyTable, Classification.Family.boundary, Classification.Family.interior]
  · exact catalog9_1_legal
  · exact catalog9_2_legal
  · exact catalog9_3_legal
  · exact catalog10_1_legal
  · exact catalog10_2_legal
  · exact catalog11_1_legal

theorem family_entry_legal (f : Family) (e : CatalogEntry)
    (he : e ∈ familyTable f) : LegalDisk f.boundary f.interior e.faces :=
  family_entry_legal_of_checked familyTable_legal f e he

theorem familyTable_bound (f : Family) :
    (familyTable f).all (entryCheck f.boundary metricCertificates) = true := by
  cases f <;> dsimp only [familyTable, Classification.Family.boundary, Classification.Family.interior]
  · exact catalog9_1_bound
  · exact catalog9_2_bound
  · exact catalog9_3_bound
  · exact catalog10_1_bound
  · exact catalog10_2_bound
  · exact catalog11_1_bound

theorem realization_in_table_orbit (f : Family) {fs : List Face} {r : ℝ}
    (hlegal : LegalDisk f.boundary f.interior fs)
    (R : Realization f.boundary f.interior fs r)
    (hoccurs : ∃ (k : ℕ) (e : CatalogEntry), (familyTable f)[k]? = some e ∧
      stateCode f.boundary f.interior fs ∈ orbitCodes f.boundary f.interior e.faces) :
    ∃ (k : ℕ) (model : TableRealization r), TableBranchRealization r (f,k) model :=
  realization_in_table_orbit_of_checked familyTable_legal f hlegal R hoccurs

private theorem actualChecks : Dispatch.Checks :=
  ⟨familyTable_bound,metricCertificates_checked,Residual.ActualData.Actual.trigTable_checked,
    Residual.Actual.certificates_checked⟩

theorem family_entry_lower (f : Family) (k : ℕ) (e : CatalogEntry)
    (he : (familyTable f)[k]? = some e) {r : ℝ}
    (R : Realization f.boundary f.interior e.faces r)
    (hr : r^2 < (squaredThreshold : ℝ)) : radius^2 ≤ r^2 :=
  Dispatch.family_entry_lower actualChecks f k e he R hr

theorem table_realization_lower {r : ℝ} {key : Family × ℕ} {model : TableRealization r}
    (hmodel : TableBranchRealization r key model) (hr : r^2 < (squaredThreshold : ℝ)) :
    radius^2 ≤ r^2 :=
  Dispatch.table_realization_lower actualChecks hmodel hr

theorem realization_lower_of_table_orbit (f : Family) {fs : List Face} {r : ℝ}
    (hlegal : LegalDisk f.boundary f.interior fs)
    (R : Realization f.boundary f.interior fs r)
    (hr : r^2 < (squaredThreshold : ℝ))
    (hoccurs : ∃ (k : ℕ) (e : CatalogEntry), (familyTable f)[k]? = some e ∧
        stateCode f.boundary f.interior fs ∈ orbitCodes f.boundary f.interior e.faces) :
    radius^2 ≤ r^2 :=
  Dispatch.realization_lower_of_table_orbit actualChecks familyTable_legal f hlegal R hr hoccurs

end
end DiskCovering.N12.Lower.Classification.Metric

namespace DiskCovering.N12.Lower.Classification
open DiskCovering.N12.Lower.Classification (actual_case_cover_of_census_of_checked actual_competitor_table_realization_of_checked)
open Root (radius)
open DiskCovering.Proof (NoStrictCover StrictCaseCover)
open Classification.OrbitCertificates DiskCovering.N12.Lower.Classification DiskCovering.N12.Lower.Classification.Metric DiskCovering.N12.Lower.Energy.Metric Classification.Metric DiskCovering.N12.Lower.Energy.Certificates.Metric DiskCovering.N12.Lower.Energy.Inputs.Metric

theorem actual_competitor_table_realization (complete : Classification.CensusGoal)
    (D : ActualCompetitor) :
    ∃ (k : ℕ) (model : TableRealization D.ρ), TableBranchRealization D.ρ (D.family,k) model :=
  actual_competitor_table_realization_of_checked familyTable_legal complete D

theorem actual_case_cover_of_census (complete : Classification.CensusGoal) :
    StrictCaseCover 12 radius TableBranchRealization :=
  actual_case_cover_of_census_of_checked familyTable_legal complete

theorem table_case_excluded (ρ : ℝ) (key : Family × ℕ) (model : TableRealization ρ)
    (hρ : ρ < radius) (hmodel : TableBranchRealization ρ key model) : False :=
  table_case_excluded_of_checked Metric.actualChecks ρ key model hρ hmodel

theorem no_strict_cover_of_census (complete : Classification.CensusGoal) :
    NoStrictCover 12 radius :=
  no_strict_cover_of_census_of_checked Metric.actualChecks familyTable_legal complete

theorem actualCompetitor_lower_of_classification (complete : Classification.CensusGoal)
    (D : ActualCompetitor) : radius^2 ≤ D.ρ^2 :=
  actualCompetitor_lower_of_classification_of_checked Metric.actualChecks familyTable_legal complete D

end DiskCovering.N12.Lower.Classification

module

public import DiskCovering.N12.Lower.Classification.TableRealization
public import DiskCovering.N12.Lower.Candidate.Realized
public import DiskCovering.N12.Lower.Residual.Realization
public import DiskCovering.N12.Lower.Energy.RealizedRows
public import DiskCovering.N12.Lower.Energy.Certificates.Inputs

@[expose] public section

/-! The complete original table dispatch, parameterized only by the actual
finite acceptance gates.  Geometry, original keys and the same face witnesses
are verified here before evaluating the independent finite providers. -/

namespace DiskCovering.N12.Lower.Classification.Metric
open Classification.Metric (TableBranchRealization TableRealization TablesLegal realization_in_table_orbit_of_checked)
open DiskCovering.N12.Lower.Energy.Metric (CatalogEntry Face FarkasInput candidateKey entryCheck entryCheck_some familyFarkas_excludes familyKeys familyTable residualIndices residual_for_key safeKeys tableAt tableAt_family)
open DiskCovering.N12.Lower.Energy.Certificates.Metric (metricCertificates)
open Root (radius squaredThreshold)
open DiskCovering.N12.Lower.Classification

theorem residual_index_mem {es : List CatalogEntry} {k : ℕ} {e : CatalogEntry}
    (he : es[k]? = some e) (hn : e.metricIndex = none) :
    k ∈ residualIndices es := by
  simp only [residualIndices,List.mem_filter,List.mem_range]
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp he
  exact ⟨bound, by simp [he, hn]⟩

private theorem mem_family_concat {α : Type*} (table : Family → List α)
    (f : Family) (x : α) (hx : x ∈ table f) :
    x ∈ table .b9i1 ++ table .b9i2 ++ table .b9i3 ++
      table .b10i1 ++ table .b10i2 ++ table .b11i1 := by
  cases f <;> simp only [List.mem_append] <;> tauto

theorem family_safeKey (f : Family) {k : ℕ} {e : CatalogEntry}
    (he : (familyTable f)[k]? = some e) (hn : e.metricIndex = none) :
    (f.boundary,f.interior,k) ∈ safeKeys := by
  have hm := residual_index_mem he hn
  have hkey : (f.boundary,f.interior,k) ∈ familyKeys f.boundary f.interior := by
    unfold familyKeys
    rw [tableAt_family]
    exact List.mem_map.mpr ⟨k,hm,rfl⟩
  exact mem_family_concat (fun g => familyKeys g.boundary g.interior) f
    (f.boundary,f.interior,k) hkey


namespace Dispatch
open Classification.Metric (TableBranchRealization TableRealization TablesLegal realization_in_table_orbit_of_checked)
open DiskCovering.N12.Lower.Energy.Metric (CatalogEntry Face FarkasInput candidateKey entryCheck entryCheck_some familyFarkas_excludes familyTable residual_for_key tableAt tableAt_family)
open DiskCovering.N12.Lower.Energy.Certificates.Metric (metricCertificates)
open Root (radius squaredThreshold)
noncomputable section

structure Checks : Prop where
  tables : ∀ f : Family,
    (familyTable f).all (entryCheck f.boundary metricCertificates) = true
  metric : metricCertificates.all DiskCovering.N12.Lower.Energy.Metric.FarkasInput.check = true
  trigonometry : DiskCovering.N12.Lower.Residual.tableCheck Residual.ActualData.Inputs.Actual.trigTable = true
  forests : ∀ c ∈ Residual.ActualData.Actual.certificates, c.check Residual.ActualData.Inputs.Actual.trigTable = true

/-- Every original representative is excluded below the same actual root,
using its own Farkas row, full energy forest, or candidate stress. -/
theorem family_entry_lower (h : Checks) (f : Family) (k : ℕ) (e : CatalogEntry)
    (he : (familyTable f)[k]? = some e) {r : ℝ}
    (R : Realization f.boundary f.interior e.faces r)
    (hr : r^2 < (squaredThreshold : ℝ)) : radius^2 ≤ r^2 := by
  have hem : e ∈ familyTable f := List.mem_of_getElem? he
  cases hm : e.metricIndex with
  | some j =>
      obtain ⟨c,hc,hB,hrows⟩ := entryCheck_some hm
        ((List.all_eq_true.mp (h.tables f)) e hem)
      have hcc : c.check = true := (List.all_eq_true.mp h.metric)
        c (List.mem_of_getElem? hc)
      exact False.elim (familyFarkas_excludes f R hr c hB hrows hcc)
  | none =>
      have hsafe := family_safeKey f he hm
      by_cases hk : (f.boundary,f.interior,k) = candidateKey
      · have hB : f.boundary = 9 := congrArg Prod.fst hk
        have hI : f.interior = 3 := congrArg (fun z : ℕ×ℕ×ℕ => z.2.1) hk
        have hf : f = Family.b9i3 := family_unique hB hI
        subst f
        have hidx : k = 21015 := congrArg (fun z : ℕ×ℕ×ℕ => z.2.2) hk
        subst k
        exact DiskCovering.N12.Lower.Candidate.catalog_candidate_lower e he R
      · obtain ⟨c,hc,hkey⟩ := residual_for_key hsafe hk
        have hB : c.boundary = f.boundary := congrArg Prod.fst hkey
        have hI : c.interior = f.interior :=
          congrArg (fun z : ℕ×ℕ×ℕ => z.2.1) hkey
        have hidx : c.index = k := congrArg (fun z : ℕ×ℕ×ℕ => z.2.2) hkey
        have he' : (tableAt c.boundary c.interior)[c.index]? = some e := by
          rw [hB,hI,hidx,tableAt_family]
          exact he
        have R' : Realization c.boundary c.interior e.faces r := by
          rw [hB,hI]
          exact R
        have hlow := DiskCovering.N12.Lower.Residual.realization_lower c hc e he' h.trigonometry (h.forests c hc) R'
        have hlow' : (squaredThreshold : ℝ) < r^2 := by
          simpa only [DiskCovering.N12.Lower.Residual.target,squaredThreshold] using hlow
        exact False.elim (lt_asymm hr hlow')

theorem table_realization_lower (h : Checks) {r : ℝ} {key : Family × ℕ} {model : TableRealization r}
    (hmodel : TableBranchRealization r key model) (hr : r^2 < (squaredThreshold : ℝ)) :
    radius^2 ≤ r^2 := by
  have hentry : (familyTable model.family)[key.2]? = some model.entry := by
    rw [hmodel.1]
    exact hmodel.2
  exact family_entry_lower h model.family key.2 model.entry hentry model.physical hr

theorem realization_lower_of_table_orbit (h : Checks) (hl : TablesLegal) (f : Family) {fs : List Face} {r : ℝ}
    (hlegal : LegalDisk f.boundary f.interior fs)
    (R : Realization f.boundary f.interior fs r)
    (hr : r^2 < (squaredThreshold : ℝ))
    (hoccurs : ∃ (k : ℕ) (e : CatalogEntry), (familyTable f)[k]? = some e ∧
        stateCode f.boundary f.interior fs ∈ orbitCodes f.boundary f.interior e.faces) :
    radius^2 ≤ r^2 := by
  obtain ⟨k, model, hmodel⟩ := realization_in_table_orbit_of_checked hl f hlegal R hoccurs
  exact table_realization_lower h hmodel hr

end
end Dispatch
end DiskCovering.N12.Lower.Classification.Metric

namespace DiskCovering.N12.Lower.Classification
open DiskCovering.N12.Lower.Classification (actual_case_cover_of_census_of_checked actual_competitor_table_realization_of_checked)
open Root (radius radius_positive radius_sq_lt_squaredThreshold)
open DiskCovering.Proof (NoStrictCover)
open DiskCovering.N12.Lower.Classification Classification.Metric DiskCovering.N12.Lower.Energy.Metric DiskCovering.N12.Lower.Energy.Certificates.Metric DiskCovering.N12.Lower.Energy.Inputs.Metric DiskCovering.N12.Lower.Classification.Metric

theorem table_case_excluded_of_checked (h : Metric.Dispatch.Checks) (ρ : ℝ) (key : Family × ℕ) (model : TableRealization ρ)
    (hρ : ρ < radius) (hmodel : TableBranchRealization ρ key model) : False := by
  have hnonneg := model.physical.radius_nonneg
  have hpositive := radius_positive
  have hs : ρ^2 < radius^2 := by nlinarith
  exact (not_le_of_gt hs)
    (Metric.Dispatch.table_realization_lower h hmodel (hs.trans radius_sq_lt_squaredThreshold))

theorem no_strict_cover_of_census_of_checked (h : Metric.Dispatch.Checks)
    (hl : Classification.Metric.TablesLegal) (complete : Classification.CensusGoal) :
    NoStrictCover 12 radius :=
  (actual_case_cover_of_census_of_checked hl complete).no_strict_cover
    (table_case_excluded_of_checked h)

theorem actualCompetitor_lower_of_classification_of_checked (h : Metric.Dispatch.Checks)
    (hl : Classification.Metric.TablesLegal) (complete : Classification.CensusGoal)
    (D : ActualCompetitor) : radius^2 ≤ D.ρ^2 := by
  obtain ⟨k, model, hmodel⟩ := actual_competitor_table_realization_of_checked hl complete D
  exact Metric.Dispatch.table_realization_lower h hmodel (actualCompetitor_below_threshold D)

end DiskCovering.N12.Lower.Classification

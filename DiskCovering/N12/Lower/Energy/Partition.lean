module

public import DiskCovering.N12.Lower.Energy.FamilyTable
public import DiskCovering.N12.Lower.Classification.OrbitCheck
public import DiskCovering.N12.Lower.Classification.GraphRealization
public import DiskCovering.N12.Lower.Residual.ActualData.Inputs
meta import DiskCovering.N12.Lower.Energy.FamilyTable
meta import DiskCovering.N12.Lower.Classification.OrbitCheck
meta import DiskCovering.N12.Lower.Classification.GraphRealization
meta import DiskCovering.N12.Lower.Residual.ActualData.Inputs

@[expose] public section
/-! Finite partition of the *actual* six input tables, including an explicit
edge-list binding for every energy forest.  Neither the face count nor a
hash is substituted for equality of the original face and rod lists. -/

namespace DiskCovering.N12.Lower.Energy.Metric
open Inputs.Metric (catalog9_3)
open Geometry.Basic (length)

open DiskCovering.N12.Lower.Classification

def candidateKey : ℕ × ℕ × ℕ := (9,3,21015)

def familyKeys (B I : ℕ) : List (ℕ × ℕ × ℕ) :=
  (residualIndices (tableAt B I)).map (fun k => (B,I,k))

def safeKeys : List (ℕ × ℕ × ℕ) :=
  familyKeys 9 1 ++ familyKeys 9 2 ++ familyKeys 9 3 ++
  familyKeys 10 1 ++ familyKeys 10 2 ++ familyKeys 11 1

theorem safeKeys_count : safeKeys.length = 132 := by native_decide
theorem candidate_in_safeKeys : candidateKey ∈ safeKeys := by native_decide

theorem residual_keys_exact :
    Residual.ActualData.Actual.certificates.map Residual.Topology.key =
      safeKeys.filter (fun k => decide (k ≠ candidateKey)) := by
  native_decide

theorem residual_for_key {k : ℕ × ℕ × ℕ}
    (hk : k ∈ safeKeys) (hne : k ≠ candidateKey) :
    ∃ c ∈ Residual.ActualData.Actual.certificates, c.key = k := by
  have hm : k ∈ safeKeys.filter (fun z => decide (z ≠ candidateKey)) := by
    simpa using And.intro hk hne
  rw [← residual_keys_exact] at hm
  exact List.mem_map.mp hm

def Face.asTriple (f : Face) : ℕ × ℕ × ℕ := (f.a,f.b,f.c)

def residualBindingCheck (c : DiskCovering.N12.Lower.Residual.Topology 202) : Bool :=
  match (tableAt c.boundary c.interior)[c.index]? with
  | none => false
  | some e => decide (
      e.metricIndex = none ∧ e.faces.map Face.asTriple = c.faces ∧
      c.vertices = graphVertexCount c.boundary c.interior e.faces ∧
      List.ofFn (fun k => ((c.edges k).1.val,(c.edges k).2.val)) =
        graphEdges c.boundary c.interior e.faces ∧
      (∀ k, (c.anchorPairs k).1.val = (c.gapPairs k).1 ∧
        (c.anchorPairs k).2.val = (c.gapPairs k).2 ∧
        (c.gapPairs k).1 < (c.gapPairs k).2 ∧ (c.gapPairs k).2 < c.boundary))

theorem all_residual_bindings_checked :
    Residual.ActualData.Actual.certificates.all residualBindingCheck = true := by
  native_decide

theorem actual_residual_binding (c : DiskCovering.N12.Lower.Residual.Topology 202)
    (hc : c ∈ Residual.ActualData.Actual.certificates) : residualBindingCheck c = true := by
  have h := all_residual_bindings_checked
  rw [List.all_eq_true] at h
  exact h c hc

def candidateFaces : List Face :=
  [⟨0,1,11⟩,⟨0,8,10⟩,⟨0,10,11⟩,⟨1,2,11⟩,⟨2,3,11⟩,
   ⟨3,4,9⟩,⟨3,9,11⟩,⟨4,5,9⟩,⟨5,6,9⟩,⟨6,7,10⟩,
   ⟨6,9,10⟩,⟨7,8,10⟩,⟨9,10,11⟩]

/-- The finite gate examines the actual option returned by one table lookup.
It does not decide an unbounded existential over `CatalogEntry`. -/
private def candidateEntryCheck (entry : Option CatalogEntry) : Bool :=
  match entry with
  | none => false
  | some e => decide (e.metricIndex = none ∧
      stateCode 9 3 e.faces ∈ orbitCodes 9 3 candidateFaces)

@[no_expose] def candidateOrbitCheck : Bool := candidateEntryCheck (catalog9_3[21015]?)

theorem candidateOrbit_checked : candidateOrbitCheck = true := by
  native_decide

private theorem candidateEntryCheck_sound (entry : Option CatalogEntry)
    (h : candidateEntryCheck entry = true) :
    ∃ e, entry = some e ∧ e.metricIndex = none ∧
      stateCode 9 3 e.faces ∈ orbitCodes 9 3 candidateFaces := by
  cases he : entry with
  | none => simp only [candidateEntryCheck, he, Bool.false_eq_true] at h
  | some e =>
      have hb : e.metricIndex = none ∧
          stateCode 9 3 e.faces ∈ orbitCodes 9 3 candidateFaces := by
        simpa only [candidateEntryCheck, he, decide_eq_true_eq] using h
      exact ⟨e, rfl, hb⟩

theorem candidate_orbit_binding :
    ∃ e, catalog9_3[21015]? = some e ∧ e.metricIndex = none ∧
      stateCode 9 3 e.faces ∈ orbitCodes 9 3 candidateFaces :=
  candidateEntryCheck_sound _ candidateOrbit_checked

end DiskCovering.N12.Lower.Energy.Metric

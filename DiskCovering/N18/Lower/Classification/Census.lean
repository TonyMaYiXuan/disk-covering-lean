module

public import DiskCovering.N18.Lower.Classification.CensusAngles
public import DiskCovering.N18.Lower.Classification.DataCensus
public import DiskCovering.N18.Lower.Classification.Transport
meta import DiskCovering.N18.Lower.Classification.CensusAngles
meta import DiskCovering.N18.Lower.Classification.DataCensus
meta import DiskCovering.N18.Lower.Classification.Transport

@[expose] public section

/-!
The actual 103731 → 11138 → 5059 finite classification chain. Routes are
ordered by the independent Lean cap/fan generator. Each check consumes that
model's whole triangle table and the original target table; equal canonical
hashes play no role. Graphs 0..5057 retain the original JSONL order; graph 5058
is the original B=12 candidate, not a copied noncandidate certificate.
-/
namespace DiskCovering.N18.Lower.Classification.Census
open Geometry.Basic (length)

def emptyModel : NormalForm := ⟨⟨⟨0, 0, 0⟩, []⟩, []⟩

structure ModelTable (domain : List NormalForm) where
  models : Array NormalForm
  binding : models.toList = domain

private def makeModelTable (domain : List NormalForm) : ModelTable domain :=
  ⟨domain.toArray, by simp⟩

opaque angularTable : ModelTable angularDomain := makeModelTable angularDomain

def angularModels : Array NormalForm := angularTable.models

def modelAt (i : Nat) : NormalForm := angularModels.getD i emptyModel

def transportAt (i : Nat) : LiteralTransport :=
  let m := modelAt i
  let r := routeAt i
  { B := m.kernel.branch.B
    source := modelFaces m
    target := (graphAt r.target).faces
    centerMap := r.centerMap
    faceMap := r.faceMap
    reflected := r.reflected }

def routeCheck (i : Nat) : Bool :=
  let m := modelAt i
  let r := routeAt i
  decide (i < routes.size ∧ r.target < graphs.size ∧
    (graphAt r.target).B = m.kernel.branch.B) && (transportAt i).check

def censusCheck : Bool :=
  decide (graphs.size = 5059 ∧ routes.size = angularDomain.length) &&
    (List.range angularDomain.length).all routeCheck

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem censusCheck_ok : censusCheck = true := by native_decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Every saved target is used by an actual admissible angular parameter. -/
theorem all_targets_used : (routes.toList.map CensusRoute.target).toFinset =
    Finset.range 5059 := by native_decide

theorem noncandidate_count : (graphs.toList.take 5058).length = 5058 := by native_decide

theorem noncandidate_counts_by_boundary :
    ([11, 12, 13] : List Nat).map (fun B =>
      ((graphs.toList.take 5058).filter (fun g => decide (g.B = B))).length)
      = [209, 2241, 2608] := by native_decide

theorem candidate_boundary : (graphAt candidateIndex).B = 12 := by native_decide

private theorem array_getD_binding {α : Type} (xs : Array α) (ys : List α)
    (h : xs.toList = ys) (d : α) (i : Fin ys.length) : xs.getD i.val d = ys.get i := by
  subst ys
  simp [Array.getD]

theorem modelAt_get (i : Fin angularDomain.length) :
    modelAt i.val = angularDomain.get i :=
  array_getD_binding angularModels angularDomain angularTable.binding emptyModel i

structure Match (m : NormalForm) where
  index : Fin 5059
  target_boundary : (graphAt index.val).B = m.kernel.branch.B
  transport : LiteralTransport
  boundary : transport.B = m.kernel.branch.B
  source : transport.source = modelFaces m
  target : transport.target = (graphAt index.val).faces
  valid : transport.Valid

def route_match (i : Fin angularDomain.length) : Match (modelAt i.val) := by
  have hh : (graphs.size = 5059 ∧ routes.size = angularDomain.length) ∧
      (List.range angularDomain.length).all routeCheck = true := by
    simpa only [censusCheck, Bool.and_eq_true, decide_eq_true_eq] using censusCheck_ok
  have hc := List.all_eq_true.mp hh.2 i.val (List.mem_range.mpr i.isLt)
  have hr : (i.val < routes.size ∧ (routeAt i.val).target < graphs.size ∧
      (graphAt (routeAt i.val).target).B = (modelAt i.val).kernel.branch.B) ∧
      (transportAt i.val).check = true := by
    simpa only [routeCheck, Bool.and_eq_true, decide_eq_true_eq] using hc
  refine { index := ⟨(routeAt i.val).target,
             by simpa only [graphs_size] using hr.1.2.1⟩
           target_boundary := hr.1.2.2
           transport := transportAt i.val
           boundary := rfl
           source := rfl
           target := rfl
           valid := LiteralTransport.valid_of_check hr.2 }

/-- Purely discrete completeness: no graph in the supplied bounded cap/fan
and actual angle domain can disappear between enumeration and the forests. -/
theorem mem_angularDomain_match {m : NormalForm} (hm : m ∈ angularDomain) :
    Nonempty (Match m) := by
  obtain ⟨i, hi⟩ := (List.exists_mem_iff_get (p := fun x : NormalForm => x = m)).mp
    ⟨m, hm, rfl⟩
  have heq : modelAt i.val = m := (modelAt_get i).trans hi
  exact ⟨heq ▸ route_match i⟩

theorem normalForm_to_record {m : NormalForm}
    (h : Admissible m) (angles : AngleRealization m) : Nonempty (Match m) :=
  mem_angularDomain_match (admissible_mem_angularDomain h angles)

/-- Explicit interface for the still separate geometric part. It requires an
actual face-table transport, all cap/fan bounds, and the actual short-window
angle inequalities. It is not manufactured from a finite-check success bit. -/
structure GeometricNormalForm (B : Nat) (actualFaces : Faces) where
  model : NormalForm
  admissible : Admissible model
  boundary : model.kernel.branch.B = B
  actualToModel : LiteralTransport
  original_boundary : actualToModel.B = B
  original_faces : actualToModel.source = actualFaces
  model_faces : actualToModel.target = modelFaces model
  transport_valid : actualToModel.Valid
  angles : AngleRealization model

theorem geometric_normal_form_has_record {B : Nat} {actualFaces : Faces}
    (g : GeometricNormalForm B actualFaces) : Nonempty (Match g.model) :=
  normalForm_to_record g.admissible g.angles

end DiskCovering.N18.Lower.Classification.Census

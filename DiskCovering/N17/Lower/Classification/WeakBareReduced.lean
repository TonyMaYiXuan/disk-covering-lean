module

public import DiskCovering.N17.Lower.Classification.WeakBarePacked
meta import DiskCovering.N17.Lower.Classification.WeakBarePacked
public import DiskCovering.N17.Lower.Classification.ReducedBareDomain
meta import DiskCovering.N17.Lower.Classification.ReducedBareDomain

@[expose] public section

/-! Pure decoder/checker for the physically proved necessary bare domain.
The soundness proof reuses the original row semantics; the only new gate
is exact equality of parameter lists with `reducedDomain`. This module
has no import of the old 18,032-row evaluated payload. -/

namespace DiskCovering.N17.Lower.Classification.WeakBareReduced
open Geometry.Basic (length)

open DiskCovering.N17.Lower.Classification.WeakBareCertificate Exact.Certificate.CompactData

/-- Rejects missing, duplicate, permuted or substituted parameter rows. -/
def check (rows : List Row) : Bool :=
  decide (rows.map Row.parameter=DiskCovering.N17.Lower.Classification.BareRoles.reducedDomain) &&
    rows.all (fun row => checkRoute row.parameter row.route)

theorem check_sound (rows : List Row) (h : check rows=true)
    (p : DiskCovering.N17.Lower.Classification.BareRoles.Parameter) (hp : p∈DiskCovering.N17.Lower.Classification.BareRoles.reducedDomain) :
    ∃ row∈rows,row.parameter=p ∧ checkRoute p row.route=true := by
  have hh : rows.map Row.parameter=DiskCovering.N17.Lower.Classification.BareRoles.reducedDomain ∧
      rows.all (fun row => checkRoute row.parameter row.route)=true := by
    simpa only [check,Bool.and_eq_true,decide_eq_true_eq] using h
  have hm : p∈rows.map Row.parameter := by rw [hh.1]; exact hp
  obtain ⟨row,hr,hp'⟩ := List.mem_map.mp hm
  refine ⟨row,hr,hp',?_⟩
  simpa only [hp'] using List.all_eq_true.mp hh.2 row hr

def readRows : Reader (List Row) := fun c => do
  let (paths,c) ← readArray WeakBareCertificate.Packed.readPath c
  let (count,c) ← readNat c
  if count ≠ DiskCovering.N17.Lower.Classification.BareRoles.reducedDomain.length then none else do
    let (rev,c) ← DiskCovering.N17.Lower.Classification.BareRoles.reducedDomain.foldlM
      (fun (state : List Row × Cursor) p => do
        let (route,c) ← WeakBareCertificate.Packed.readRoute paths p state.2
        return (⟨p,route⟩::state.1,c)) ([],c)
    return (rev.reverse,c)

def decode (payload : Payload) : Option (List Row) :=
  Exact.Certificate.CompactData.parse payload readRows

theorem empty_rejected : check []=false := by native_decide

/-- A route parser or data selector never supplies geometric hypotheses.
The caller must prove actual membership before using the dispatch. -/
theorem dispatch_excludes_negative (rows : List Row) (h : check rows=true)
    (p : DiskCovering.N17.Lower.Classification.BareRoles.Parameter) (hp : p∈DiskCovering.N17.Lower.Classification.BareRoles.reducedDomain)
    (X : Residual.Roles.PhysicalRealization (DiskCovering.N17.Lower.Classification.BareRoles.graph p)) :
    ∃ row∈rows,row.parameter=p ∧
      (row.route=.role ∨ ∃ seed shift reflected,row.route=.scalar seed shift reflected) ∧
      checkRoute p row.route=true := by
  obtain ⟨row,hr,hp',hc⟩ := check_sound rows h p hp
  refine ⟨row,hr,hp',?_,hc⟩
  cases he : row.route with
  | negative c =>
      have hneg : c.check p=true := by simpa only [he,checkRoute] using hc
      exact False.elim (c.excludes p hneg X)
  | role => exact Or.inl rfl
  | scalar seed shift reflected => exact Or.inr ⟨seed,shift,reflected,rfl⟩

end DiskCovering.N17.Lower.Classification.WeakBareReduced

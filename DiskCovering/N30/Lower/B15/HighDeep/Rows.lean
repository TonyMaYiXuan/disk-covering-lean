module

public import DiskCovering.N30.Lower.B15.Annulus.WordDomain
public import DiskCovering.N30.Lower.B15.HighDeep.Models
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B15.HighDeep

structure Row where
  id : Nat
  physical : DiskCovering.N30.Lower.B15.Annulus.Row

def readFaces (id : Nat) : StateT Exact.Certificate.CompactStream.Cursor Option (List (List Nat)) :=
  fun c => do return (← models[id]?,c)

def readRow : StateT Exact.Certificate.CompactStream.Cursor Option Row := do
  let id ← Exact.Certificate.CompactStream.readNat
  let faces ← readFaces id
  return ⟨id,← DiskCovering.N30.Lower.B15.Annulus.readPhysicalRowCS faces⟩

def decode (p : Exact.Certificate.CompactStream.Payload) : Option (List Row) :=
  Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readRow)

def checkRow (r : Row) : Bool :=
  decide (models[r.id]?=some r.physical.faces ∧ r.physical.word=DiskCovering.N30.Lower.B15.Annulus.secondResidual) &&
    DiskCovering.N30.Lower.B15.Annulus.checkRow r.physical

theorem facts (r : Row) (h : checkRow r=true) :
    models[r.id]?=some r.physical.faces ∧ r.physical.word=DiskCovering.N30.Lower.B15.Annulus.secondResidual :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

theorem row_sound (r : Row) (h : checkRow r=true) : DiskCovering.N30.Lower.B15.Annulus.Valid r.physical :=
  DiskCovering.N30.Lower.B15.Annulus.row_sound _ (Bool.and_eq_true_iff.mp h).2

def accepts (p : Exact.Certificate.CompactStream.Payload) (ids : List Nat) : Bool :=
  match decode p with
  | none => false
  | some rs => decide (rs.map Row.id=ids) && rs.all checkRow

abbrev Checked := {rs : List Row // rs.all checkRow=true}
def checked (p : Exact.Certificate.CompactStream.Payload) (ids : List Nat) (h : accepts p ids=true) : Checked := by
  refine ⟨(decode p).getD [],?_⟩
  cases hr : decode p with
  | none => simp [accepts,hr] at h
  | some rs => rw [accepts,hr] at h; exact (Bool.and_eq_true_iff.mp h).2

theorem checked_ids (p : Exact.Certificate.CompactStream.Payload) (ids : List Nat) (h : accepts p ids=true) :
    (checked p ids h).val.map Row.id = ids := by
  cases hr : decode p with
  | none => simp [accepts,hr] at h
  | some rs =>
    have ha := h
    rw [accepts,hr] at ha
    simpa [checked,hr] using (of_decide_eq_true (Bool.and_eq_true_iff.mp ha).1 : rs.map Row.id=ids)

end DiskCovering.N30.Lower.B15.HighDeep

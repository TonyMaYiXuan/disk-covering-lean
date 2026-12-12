module

public import DiskCovering.N30.Lower.B17.BareCollar.Domain
public import DiskCovering.N30.Lower.B17.BareCollar.Budgets
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B17.BareCollar
open Geometry.Basic (length)

open B16.Individual.Hermitian
open B15.Annulus (Site site)

abbrev Edge := Site × Site
def Face.edges (f : Face) : List Edge := [(f.a,f.b),(f.b,f.c),(f.c,f.a)]
def den : Int := 100000
def ground (i : Site) (w : Int) : Energy.Graph.IntegerGram.Vector 73 := if i=0 then [] else [(i,w)]
def incidence (e : Edge × Nat) : Incidence 73 :=
  ⟨0,ground e.1.1 1 ++ ground e.1.2 (-1),4*(e.2 : Int)⟩
def orientation (e : Edge) : List (Atom 73) :=
  if e.1=0 ∨ e.2=0 then [] else [⟨e.1,e.2,0,den⟩]

structure Row where
  id : Nat
  weights : List Nat
  bits : Nat
  columns : List (Energy.Graph.IntegerGram.Vector 146)

def Row.faces (r : Row) := (shape r.id).faces (collar r.id)
def Row.legs (r : Row) : List Edge := r.faces.zipIdx.flatMap fun t =>
  let c := site ((shape r.id).vertexCount (collar r.id)+t.2)
  [(c,t.1.a),(c,t.1.b),(c,t.1.c)]

def Row.system (r : Row) : System 73 :=
  ⟨(r.legs.zip r.weights).map incidence,(r.faces.flatMap Face.edges).flatMap orientation⟩
def checkRow (r : Row) : Bool :=
  decide (r.id<214 ∧ r.weights.length=r.legs.length ∧ budgets[r.id]?=some (some r.weights.sum)) &&
    DiskCovering.N30.Lower.Energy.IntegerGramSchur.checkForm 1024 r.system.form

abbrev Reader (α : Type) := StateT Exact.Certificate.CompactStream.Cursor Option α
def readRow : Reader Row := do
  let id ← Exact.Certificate.CompactStream.readNat
  let ws ← Exact.Certificate.CompactStream.readList Exact.Certificate.CompactStream.readNat
  return ⟨id,ws,0,[]⟩

def decode (p : Exact.Certificate.CompactStream.Payload) : Option (List Row) :=
  Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readRow)

def accepts (p : Exact.Certificate.CompactStream.Payload) (ids : List Nat) : Bool :=
  match decode p with
  | none => false
  | some rs => decide (rs.map Row.id=ids) && rs.all checkRow
abbrev Checked := {l : List Row // l.all checkRow=true}

def checked (p : Exact.Certificate.CompactStream.Payload) (ids : List Nat) (h : accepts p ids=true) : Checked := by
  refine ⟨(decode p).getD [],?_⟩
  cases hr : decode p with
  | none => simp [accepts,hr] at h
  | some rs => rw [accepts,hr] at h; exact (Bool.and_eq_true_iff.mp h).2

theorem checked_ids (p : Exact.Certificate.CompactStream.Payload) (ids : List Nat) (h : accepts p ids=true) :
    (checked p ids h).val.map Row.id=ids := by
  cases hr : decode p with
  | none => simp [accepts,hr] at h
  | some rs =>
    have hp:=h
    rw [accepts,hr] at hp
    simpa [checked,hr] using (of_decide_eq_true (Bool.and_eq_true_iff.mp hp).1 : rs.map Row.id=ids)

end DiskCovering.N30.Lower.B17.BareCollar

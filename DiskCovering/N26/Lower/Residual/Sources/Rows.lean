module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.Exact.Certificate.DecodedBlocks

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Sources

open Exact.Certificate.CompactStream

/-- Original sparse integer JSON. The root of each source record is an array;
    child arrays, repeated entries, empty arrays and signed integers are retained. -/
inductive Tree where
  | integer (value : Int)
  | array (children : List Tree)
  deriving Inhabited

def unzig (n : Nat) : Int :=
  if n % 2 = 0 then (n/2 : Nat) else -((n/2 : Nat) : Int)-1

def readTree : Nat → Reader Tree
  | 0 => fun _ => none
  | depth+1 => fun c => do
    let (tag,c) ← readInt c
    if tag < 0 then
      let width := (-tag-1).toNat
      if c.data.size-c.offset < width then none else do
        let (children,c) ← readMany (readTree depth) width c
        return (.array children,c)
    else return (.integer (unzig tag.toNat),c)

def decode (p : Payload) : Option (List Tree) := parse p (readList (readTree 32))

def fields : Tree → List Tree
  | .array xs => xs
  | .integer _ => []

def isRow : Tree → Bool
  | .array _ => true
  | .integer _ => false

def check (count : Nat) (p : Payload) : Bool :=
  match decode p with
  | none => false
  | some rows => rows.length == count && rows.all isRow

theorem check_sound {n : Nat} {p : Payload} (h : check n p = true) :
    decode p = some ((decode p).getD []) ∧
    ((decode p).getD []).length = n ∧ ((decode p).getD []).all isRow = true := by
  cases he : decode p with
  | none => simp [check, he] at h
  | some rows =>
    simp only [check, he, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨rfl, h⟩

abbrev CheckedRows := {rows : List Tree // rows.all isRow = true}
abbrev Decoded := Exact.Certificate.IndexedBlocks.DecodedBlock decode

/-- Consumers may inspect the first-level fields of the original records without
    proving anything by converting a large assembled catalog by definitional equality. -/
def decodedFields (p : Payload) : Option (List (List Tree)) :=
  (decode p).map (List.map fields)

theorem project_fields (blocks : List Decoded) :
    (blocks.map Exact.Certificate.IndexedBlocks.DecodedBlock.rows).flatten.map fields =
      (blocks.map Exact.Certificate.IndexedBlocks.DecodedBlock.code).flatMap
        (fun p => (decodedFields p).getD []) := by
  apply Exact.Certificate.IndexedBlocks.decodedBlocks_map_project
  intro p h
  cases he : decode p with
  | none => simp [he] at h
  | some rows => simp [decodedFields,he]

def indexed (blocks : List CheckedRows) := Exact.Certificate.IndexedBlocks.ofCheckedLists isRow blocks

end DiskCovering.N26.Lower.Residual.Sources

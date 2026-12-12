module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N25.Lower.B16.Wheel.UniformEars.Model
meta import DiskCovering.N25.Lower.B16.Wheel.UniformEars.Model

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Wheel.UniformEars.Block000
open DiskCovering.Geometry.Basic (length)

abbrev Row := Entry
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B16.Wheel.UniformEars.Entry.check
abbrev blockSize : Nat := 16
def payload : DiskCovering.Exact.Certificate.CompactData.Payload := ⟨561, "!mwWVAskLAwQDBgQGBQgFAAYIBggIBwUGBggGBwYIBggHAAYAAAAHCAAIAAAAAAcAAAAICAgAAAAAAAAAAAAIAAAIAAAAAAAAAAAAAAAAAAAAAAAIAAAABwAGAAAAAAAACAAIAAAAAAAAAAAAAAAAAAAACAgAAAgAAAAAAAAAAAAAAAAIAAAGAAYABwAICAAACAAIAAAAAAAIAAAACAAHBwAAAAAAAAgAAAAIAAAABwAAAAAACAAHAAgABwAAAAgAAAAAAAAACAAAAAAIAAgAAAAAAAAIAAAICAAHBggACAAAAAgAAAAIAAAAAAAAAAcAAAAIAAAACAAAAAgACAAHCAAACAAHAOC3neYIyCyeaQ9ZLQQWm5BGCFdGe5IKVNS86Xl_6NofFG-v08tnmSOEEK2E7LX-RfVPyjCjcbzBJoVosp8Iq0Ej9aLIccVaDJRUbWQtExBWe0aXrHabjgQXHEjpgQskxvmHS7zDyrmeYJX9yeY_JZCCDCeHTlf255T-pBSrKl80vL76vQZGOBCwuPG1_Yb0m-8upva1teo5bvEuUsi9EsYE0fJBmiwIMN3xQfdnsSL-Lm0rBUvscW7rgA"⟩

/-- Supply a `CompactData.Reader (List Row)` for the original row order.
`PackedData.parse` checks complete consumption. The same gate checks the
row count and runs the original predicate on each row. -/
def decodeRows (data : DiskCovering.Exact.Certificate.CompactData.Payload) : Option (List Row) :=
  DiskCovering.Exact.Certificate.PackedData.parse data (DiskCovering.Exact.Certificate.CompactData.readList readEntry)

def check (data : DiskCovering.Exact.Certificate.CompactData.Payload) : Bool :=
  match decodeRows data with
  | none => false
  | some decoded => (decoded.length == blockSize) && decoded.all accept

theorem checked : check payload = true := by
  native_decide

def rows : List Row := (decodeRows payload).getD []

private theorem block_sound_of (data : DiskCovering.Exact.Certificate.CompactData.Payload) (ok : check data = true) :
    decodeRows data = some ((decodeRows data).getD []) ∧
    ((decodeRows data).getD []).length = blockSize ∧ ((decodeRows data).getD []).all accept = true := by
  cases h : decodeRows data with
  | none => simp [check, h] at ok
  | some decoded =>
    simp only [check, h, Bool.and_eq_true, beq_iff_eq] at ok
    exact ⟨by simp only [Option.getD_some], by simpa only [h, Option.getD_some] using ok⟩

theorem block_sound : decodeRows payload = some rows ∧
    rows.length = blockSize ∧ rows.all accept = true :=
  block_sound_of payload checked

def checkedRows : {data : List Row // data.all accept = true} :=
  ⟨rows, block_sound.2.2⟩

attribute [irreducible] payload rows

end DiskCovering.N25.Lower.B16.Wheel.UniformEars.Block000

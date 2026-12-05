module

public import DiskCovering.N27.Lower.Posterior.Dictionary
public import DiskCovering.N27.Lower.PhaseClosure.CompactOrdinaryFormat

@[expose] public section

namespace DiskCovering.N27.Posterior

open PhaseClosure.CompactSourcesCodec PhaseClosure.CompactOrdinaryKernel
open Residual

abbrev Entry (n : Nat) := Nat × Data × List (TypedPacked n)

namespace Format

def lengthDelimited {α : Type} (read : Parser α) : Parser α := do
  let length ← nat
  let state ← get
  if state.position + length ≤ state.words.size then
    let some item := parseWords read (state.words.extract state.position (state.position + length))
      | reject
    set { state with position := state.position + length }
    return item
  else reject

def entry (n : Nat) : Parser (Entry n) := do
  let key ← nat
  let pieces ← nat
  let reference ← data
  if reference.geometry.B ≠ n+1 then reject else
    match pieces with
    | 1 =>
      let item ← lengthDelimited (typedRecordWithPhysical n reference reference)
      return (key, reference, [item])
    | 4 =>
      if n ≠ 15 ∨ key ≠ 2245 then reject else
        let items ← fixedList pieces (do
          let physical ← data
          lengthDelimited (typedRecordWithPhysical n reference physical))
        return (key, reference, items)
    | _ => reject

def block (n : Nat) : Parser (List (Entry n)) := do
  let version ← nat
  let owner ← nat
  let count ← nat
  if version = 1 ∧ owner = n+1 ∧ 5 ≤ count ∧ count ≤ 30 then
    fixedList count (entry n)
  else reject
end Format

def readBlock (n : Nat) (code : String) : Option (List (Entry n)) := do
  parseWords (Format.block n) (← dictionaryWords code)

end DiskCovering.N27.Posterior

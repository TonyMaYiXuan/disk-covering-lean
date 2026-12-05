module

public import DiskCovering.N27.Lower.PhaseClosure.CompactSourcesCodec

@[expose] public section

namespace DiskCovering.N27.Posterior

open PhaseClosure.CompactSourcesCodec

namespace Dictionary

def table (steps : List Nat) : Option (Array Nat) := do
  let (_, values) ← steps.foldlM (fun (state : Nat × Array Nat) delta =>
    if delta = 0 then none else
      let next := state.1 + delta
      some (next, state.2.push next)) (127, (List.range 128).toArray)
  return values

def document : Parser (List Nat × (Nat × List Command)) := do
  if (← nat) ≠ 1 then reject else
    return (← list nat, ← compressedDocument)

end Dictionary

/-- Expand one strictly increasing local dictionary, rejecting a bad symbol
or an invalid backwards copy before any mathematical record is constructed. -/
def dictionaryWords (text : String) : Option (Array Nat) := do
  let (steps, total, commands) ← parse Dictionary.document text
  let values ← Dictionary.table steps
  let indices ← expand total commands
  indices.mapM (fun i => values[i]?)

end DiskCovering.N27.Posterior

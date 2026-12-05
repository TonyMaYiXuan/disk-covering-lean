module

public import DiskCovering.N27.Lower.PhaseClosure.CompactProductData

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16MaskProgram

open PhaseClosure CompactSourcesCodec CompactProductData

/-- The columns name actual central incidences. The ordinary family checker subsequently
checks every choice, so this pure reconstruction never certifies a geometric inclusion. -/
def nextMask (width : Nat) (columns masks : Array Nat) : Parser Nat := do
  let tag ← nat
  if tag=0 then return ← parseMask
  if tag=5 then return 2^width-1
  if tag<1 ∨ 4<tag then reject else
    let parent ← fin masks.size
    let a := masks[parent.val]'parent.isLt
    let cut ← if tag=1 ∨ tag=3 then do
      let col ← fin columns.size
      pure (columns[col.val]'col.isLt)
    else do
      let pivot ← fin (width+1)
      pure (2^pivot.val-1)
    let yes := a &&& cut
    return if tag≤2 then yes else a ^^^ yes

def parser (width : Nat) (columns : Array Nat) : Parser (Family 16) := do
  let size ← nat
  let masks ← (List.range size).foldlM (fun (vs : Array Nat) _ => do
    let v ← nextMask width columns vs
    pure (vs.push v)) #[]
  let sels ← array (parseSelection masks)
  let leaves ← array (parseLeaf 16)
  let forests ← array (parseForest sels leaves.size)
  return ⟨masks,leaves,forests⟩

def decode (width : Nat) (columns : Array Nat) (text : String) : Option (Family 16) :=
  parseCompressed (parser width columns) text

end DiskCovering.N27.Posterior.Product.B16MaskProgram

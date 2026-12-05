module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Core
public import DiskCovering.N27.Lower.PhaseClosure.CompactSourcesCodec
public import DiskCovering.Exact.Certificate.DecodedBlocks

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle

open PhaseClosure PhaseClosure.CompactSourcesCodec

def readRoute : Parser Route := do
  let a ← fin 17
  let b ← fin 17
  let first ← fin 27
  let rest ← list (fin 27)
  if rest.length≤3 then pure ⟨a,b,first,rest⟩ else reject

def routes (text : String) : Option (List Route) := parse (list readRoute) text

def readStep (pool : Array Route) : Parser Step := do
  let k ← nat
  if h : k<17 then return .gap ⟨k,h⟩
  if h : k<34 then return .order ⟨k-17,by omega⟩
  match pool[k-34]? with
    | some p => return .path p
    | none => reject

def decodeRows (pool : Array Route) (text : String) : Option (List (List Step)) :=
  parse (list (list (readStep pool))) text

end DiskCovering.N27.Posterior.PathCycle

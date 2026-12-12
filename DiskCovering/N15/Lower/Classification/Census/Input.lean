module

public import DiskCovering.N15.Lower.Classification.Census.Dispatch
public import DiskCovering.Exact.Certificate.CompactData

@[expose] public section

namespace DiskCovering.N15.Lower.Classification.Census

open Exact.Certificate.CompactData

def readFace : Reader Face := fun c => do
  let (a,c) ← readNat c
  let (b,c) ← readNat c
  let (d,c) ← readNat c
  return ((a,b,d),c)

def readModel : Reader Model := fun c => do
  let (B,c) ← readNat c
  let (faces,c) ← readList readFace c
  return (⟨B,faces⟩,c)

def readFarkasCase : Reader FarkasCase := fun c => do
  let (m,c) ← readModel c
  let (k,c) ← readNat c
  return (⟨m,k⟩,c)

def readTransport : Reader TransportData := fun c => do
  let (centers,c) ← readList readNat c
  let (forward,c) ← readList readNat c
  let (inverse,c) ← readList readNat c
  let (shift,c) ← readNat c
  let (reflected,c) ← readNat c
  if reflected > 1 then none else
    return (⟨centers,forward,inverse,shift,reflected == 1⟩,c)

def readDispatchRow : Reader DispatchRow := fun c => do
  let (tag,c) ← readNat c
  let (index,c) ← readNat c
  let (t,c) ← readTransport c
  if tag = 0 then return (⟨.farkas index,t⟩,c)
  else if tag = 1 then return (⟨.tree index,t⟩,c)
  else none

def readCensus : Reader CensusCertificate := fun c => do
  let (farkas,c) ← readArray readFarkasCase c
  let (r10,c) ← readList readDispatchRow c
  let (r11,c) ← readList readDispatchRow c
  return (⟨farkas,r10,r11⟩,c)

def parseCensus (p : Payload) : Option CensusCertificate := parse p readCensus

end DiskCovering.N15.Lower.Classification.Census

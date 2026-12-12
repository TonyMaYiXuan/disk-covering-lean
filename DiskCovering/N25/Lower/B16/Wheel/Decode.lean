module

public import DiskCovering.N25.Lower.B16.Wheel.SourcePaths
public import DiskCovering.Exact.Certificate.PackedData

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Wheel.Energy

open Exact.Certificate.CompactData B15.DoubleFan

abbrev Code := Exact.Certificate.CompactData.Payload × Exact.Certificate.CompactData.Payload

private def readPair : Reader (Nat × Nat) := fun c => do
  let (i,c) ← readNat c
  let (j,c) ← readNat c
  return ((i,j),c)

private def readSite : Reader (Fin 25) := fun c => do
  let (i,c) ← readNat c
  if h : i<25 then return (⟨i,h⟩,c) else none

private def readFace : Reader Triple := fun c => do
  let (i,c) ← readSite c
  let (j,c) ← readSite c
  let (k,c) ← readSite c
  return ((i,j,k),c)

@[no_expose] def readHeader : Reader Header := fun c => do
  let (w,c) ← readArray readNat c
  let (ears,c) ← readArray readNat c
  let (choices,c) ← readArray readPair c
  let (faces,c) ← readArray readFace c
  return (⟨w,ears,choices,faces⟩,c)

private def readCell : Reader PhasePair := fun c => do
  let (v,c) ← readArray readInt c
  if v.size=0 then return (default,c) else if v.size=12 then
    let q (k : Nat) (power : Nat) : ℚ := ((v.getD k 0 : Int) : ℚ)/10^power
    return (⟨⟨q 0 9,⟨q 3 12,q 4 12⟩,⟨q 5 12,q 6 12⟩⟩,
      q 1 9,q 2 9,q 8 13,q 9 13,q 10 13,q 11 13,q 7 12⟩,c)
  else none

private def readTerm : Reader Term := fun c => do
  let (p,c) ← DiskCovering.Energy.Graph.Exact.SparseGram.readRational c
  let (a,c) ← readList DiskCovering.Energy.Graph.Exact.SparseGram.readPhaseEntry c
  let (b,c) ← readList DiskCovering.Energy.Graph.Exact.SparseGram.readPhaseEntry c
  return (⟨p,a,b⟩,c)

private def readCut : Reader (Array ℚ × List Term) := fun c => do
  let (v,c) ← readArray DiskCovering.Energy.Graph.Exact.SparseGram.readRational c
  let (ts,c) ← readList readTerm c
  if v.size=16 then return ((v,ts),c) else none

private def readBody : Reader (Header → Model) := fun c => do
  let (w,c) ← readArray readNat c
  let (d,c) ← readArray readInt c
  let (p,c) ← readArray readCell c
  let (cuts,c) ← readList readCut c
  let (last,c) ← readList readTerm c
  if d.size=256 ∧ p.size=120 then return (fun h => ⟨h,w,d,p,cuts,last⟩,c) else none

private def attach : List Header → List (Header → Model) → Option (List Model)
  | [], [] => some []
  | h::hs, b::bs => (attach hs bs).map (List.cons (b h))
  | _,_ => none

/-- The source identity is set here, independently of the arithmetic body. -/
def parseHeaders (p : Code) : Option (List Header) := Exact.Certificate.PackedData.parse p.1 (readList readHeader)

@[no_expose] def parseFull (p : Code) : Option (List Model) := do
  let heads ← parseHeaders p
  let bodies ← Exact.Certificate.PackedData.parse p.2 (readList readBody)
  let rows ← attach heads bodies
  if rows.map Model.header=heads then return rows else none

theorem parse_compatible (p : Code) (valid : (parseFull p).isSome=true) :
    ((parseFull p).getD []).map Model.header=(parseHeaders p).getD [] := by
  cases hh : parseHeaders p with
  | none => simp [parseFull,hh] at valid
  | some heads =>
    cases hb : Exact.Certificate.PackedData.parse p.2 (readList readBody) with
    | none => simp [parseFull,hh,hb] at valid
    | some bodies =>
      cases ha : attach heads bodies with
      | none => simp [parseFull,hh,hb,ha] at valid
      | some rows =>
        by_cases eqn : rows.map Model.header=heads
        · simp [parseFull,hh,hb,ha,eqn]
        · simp [parseFull,hh,hb,ha,eqn] at valid

end DiskCovering.N25.Lower.B16.Wheel.Energy

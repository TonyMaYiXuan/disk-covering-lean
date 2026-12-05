module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit

@[expose] public section

/-! CompactData decoder for `B15.NonWheel.FaceCuts` row entries. -/

namespace DiskCovering.N25.B15.NonWheel.FaceCuts.Codec

open _root_.DiskCovering NineExterior.WindowReplay FaceCircuit

private def readFin (n : Nat) : CompactData.Reader (Fin n) := fun c => do
  let (v, c) ← CompactData.readNat c
  if h : v < n then return (⟨v, h⟩, c) else none

private def readTriangle : CompactData.Reader Triangle := fun c => do
  let (a, c) ← CompactData.readNat c
  let (b, c) ← CompactData.readNat c
  let (d, c) ← CompactData.readNat c
  return ((a, b, d), c)

private def readKind : CompactData.Reader Kind := fun c => do
  let (t, c) ← CompactData.readNat c
  match t with
  | 0 => return (.rise, c)
  | 1 => return (.monotone, c)
  | 2 =>
      let (i, c) ← readFin 9 c
      return (.same i, c)
  | 3 =>
      let (i, c) ← readFin 9 c
      let (j, c) ← readFin 9 c
      return (.linked i j, c)
  | _ => none

private def readLeg : CompactData.Reader Leg := fun c => do
  let (t, c) ← CompactData.readNat c
  if t = 0 then
    let (a, c) ← readFin 15 c
    let (b, c) ← readFin 15 c
    let (k, c) ← readKind c
    return (.shoulder ⟨a, b, k⟩, c)
  else if t = 1 then
    let (f, c) ← readTriangle c
    let (a, c) ← readFin 15 c
    let (b, c) ← readFin 15 c
    return (.original f a b, c)
  else none

private def readObstruction : CompactData.Reader Obstruction := fun c => do
  let (t, c) ← CompactData.readNat c
  if t = 0 then
    let (f, c) ← readTriangle c
    return (.empty f, c)
  else if t = 1 then
    let (steps, c) ← CompactData.readList readLeg c
    return (.walk ⟨steps.toArray⟩, c)
  else none

private def readRowEntry : CompactData.Reader RowEntry := fun c => do
  let (w, c) ← readFin 674 c
  let (rules, c) ← CompactData.readList readObstruction c
  return (⟨w, rules⟩, c)

@[no_expose] def decodeRows (p : CompactData.Payload) : List RowEntry :=
  (CompactData.parse p (CompactData.readList readRowEntry)).getD []

end DiskCovering.N25.B15.NonWheel.FaceCuts.Codec

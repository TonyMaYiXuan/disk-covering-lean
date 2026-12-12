module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit

@[expose] public section

/-! CompactData decoder for `B15.NonWheel.FaceCuts` row entries. -/

namespace DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec

open _root_.DiskCovering K9.Exterior.NineExterior.WindowReplay DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit

private def readFin (n : Nat) : Exact.Certificate.CompactStream.Reader (Fin n) := fun c => do
  let (v, c) ← Exact.Certificate.CompactStream.readNat c
  if h : v < n then return (⟨v, h⟩, c) else none

private def readTriangle : Exact.Certificate.CompactStream.Reader Triangle := fun c => do
  let (a, c) ← Exact.Certificate.CompactStream.readNat c
  let (b, c) ← Exact.Certificate.CompactStream.readNat c
  let (d, c) ← Exact.Certificate.CompactStream.readNat c
  return ((a, b, d), c)

private def readKind : Exact.Certificate.CompactStream.Reader Kind := fun c => do
  let (t, c) ← Exact.Certificate.CompactStream.readNat c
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

private def readLeg : Exact.Certificate.CompactStream.Reader Leg := fun c => do
  let (t, c) ← Exact.Certificate.CompactStream.readNat c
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

private def readObstruction : Exact.Certificate.CompactStream.Reader Obstruction := fun c => do
  let (t, c) ← Exact.Certificate.CompactStream.readNat c
  if t = 0 then
    let (f, c) ← readTriangle c
    return (.empty f, c)
  else if t = 1 then
    let (steps, c) ← Exact.Certificate.CompactStream.readList readLeg c
    return (.walk ⟨steps.toArray⟩, c)
  else none

private def readRowEntry : Exact.Certificate.CompactStream.Reader RowEntry := fun c => do
  let (w, c) ← readFin 674 c
  let (rules, c) ← Exact.Certificate.CompactStream.readList readObstruction c
  return (⟨w, rules⟩, c)

@[no_expose] def decodeRows (p : Exact.Certificate.CompactStream.Payload) : List RowEntry :=
  (Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readRowEntry)).getD []

end DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec

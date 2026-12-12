module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model

@[expose] public section

/-! CompactData decoder for `B15.NonWheel.PhaseDirect` blocks. -/

namespace DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

open _root_.DiskCovering K9.Exterior.NineExterior.WheelFaces

/-- Bank of certified source signatures referenced by index in a compact payload. -/
inductive SourceBank where
  | main (shapes : List DiskCovering.N25.Lower.B15.PhaseArea.Shape) (bank : DiskCovering.N25.Lower.B15.PhaseArea.Public DiskCovering.N25.Lower.B15.PhaseArea.arcs)
      (align : bank.shapes = shapes)
  | extra (bank : {ss : List DiskCovering.N25.Lower.B15.PhaseExtra.Signature // DiskCovering.N25.Lower.B15.PhaseExtra.Certified ss})

private def readFin (n : Nat) : Exact.Certificate.CompactStream.Reader (Fin n) := fun c => do
  let (v, c) ← Exact.Certificate.CompactStream.readNat c
  if h : v < n then return (⟨v, h⟩, c) else none

private def readNeed : Exact.Certificate.CompactStream.Reader Need := fun c => do
  let (a, c) ← readFin 10 c
  let (b, c) ← readFin 10 c
  let (d, c) ← readFin 10 c
  return (⟨a, b, d⟩, c)

private def readTag : Exact.Certificate.CompactStream.Reader Tag := fun c => do
  let (t, c) ← Exact.Certificate.CompactStream.readNat c
  match t with
  | 0 =>
      let (i, c) ← readFin 9 c
      let (k, c) ← Exact.Certificate.CompactStream.readNat c
      return (.ordinary i k, c)
  | 1 =>
      let (i, c) ← readFin 9 c
      let (k, c) ← Exact.Certificate.CompactStream.readNat c
      return (.chord i k, c)
  | 2 =>
      let (p, c) ← readFin 15 c
      return (.ear p, c)
  | 3 =>
      let (i, c) ← readFin 9 c
      return (.spoke i, c)
  | _ => none

private def readData (banks : Array SourceBank) : Exact.Certificate.CompactStream.Reader Data := fun c => do
  let (key, c) ← readFin 674 c
  let (needs, c) ← Exact.Certificate.CompactStream.readList readNeed c
  let (tags, c) ← Exact.Certificate.CompactStream.readList readTag c
  let (bIdx, c) ← Exact.Certificate.CompactStream.readNat c
  let (rIdx, c) ← Exact.Certificate.CompactStream.readNat c
  if hb : bIdx < banks.size then
    let light : Light := ⟨needs, tags⟩
    let d? := match banks[bIdx] with
      | .main shapes bank align => DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data.decodeMain key light shapes bank align rIdx
      | .extra bank => DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data.decodeExtra key light bank rIdx
    match d? with
    | some d => return (d, c)
    | none => none
  else none

@[no_expose] def decodeBlock (banks : Array SourceBank) (p : Exact.Certificate.CompactStream.Payload) :
    Option (Array Data) :=
  (Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList (readData banks))).map List.toArray

end DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

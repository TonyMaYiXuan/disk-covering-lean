module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model

@[expose] public section

/-! CompactData decoder for `B15.NonWheel.PhaseDirect` blocks. -/

namespace DiskCovering.N25.B15.NonWheel.PhaseDirect.Codec

open _root_.DiskCovering NineExterior.WheelFaces PhaseDirect

/-- Bank of certified source signatures referenced by index in a compact payload. -/
inductive SourceBank where
  | main (shapes : List PhaseArea.Shape) (bank : PhaseArea.Public PhaseArea.arcs)
      (align : bank.shapes = shapes)
  | extra (bank : {ss : List PhaseExtra.Signature // PhaseExtra.Certified ss})

private def readFin (n : Nat) : CompactData.Reader (Fin n) := fun c => do
  let (v, c) ← CompactData.readNat c
  if h : v < n then return (⟨v, h⟩, c) else none

private def readNeed : CompactData.Reader Need := fun c => do
  let (a, c) ← readFin 10 c
  let (b, c) ← readFin 10 c
  let (d, c) ← readFin 10 c
  return (⟨a, b, d⟩, c)

private def readTag : CompactData.Reader Tag := fun c => do
  let (t, c) ← CompactData.readNat c
  match t with
  | 0 =>
      let (i, c) ← readFin 9 c
      let (k, c) ← CompactData.readNat c
      return (.ordinary i k, c)
  | 1 =>
      let (i, c) ← readFin 9 c
      let (k, c) ← CompactData.readNat c
      return (.chord i k, c)
  | 2 =>
      let (p, c) ← readFin 15 c
      return (.ear p, c)
  | 3 =>
      let (i, c) ← readFin 9 c
      return (.spoke i, c)
  | _ => none

private def readData (banks : Array SourceBank) : CompactData.Reader Data := fun c => do
  let (key, c) ← readFin 674 c
  let (needs, c) ← CompactData.readList readNeed c
  let (tags, c) ← CompactData.readList readTag c
  let (bIdx, c) ← CompactData.readNat c
  let (rIdx, c) ← CompactData.readNat c
  if hb : bIdx < banks.size then
    let light : Light := ⟨needs, tags⟩
    let d? := match banks[bIdx] with
      | .main shapes bank align => Data.decodeMain key light shapes bank align rIdx
      | .extra bank => Data.decodeExtra key light bank rIdx
    match d? with
    | some d => return (d, c)
    | none => none
  else none

@[no_expose] def decodeBlock (banks : Array SourceBank) (p : CompactData.Payload) :
    Option (Array Data) :=
  (CompactData.parse p (CompactData.readList (readData banks))).map List.toArray

end DiskCovering.N25.B15.NonWheel.PhaseDirect.Codec

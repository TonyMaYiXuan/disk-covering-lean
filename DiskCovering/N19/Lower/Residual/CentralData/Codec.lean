module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.CentralRangeCheck

@[expose] public section

/-! Compact integer-stream decoder for central-range partition certificates. -/
namespace DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Codec

open Exact.Certificate.CompactStream DiskCovering.N19.Lower.Residual.Hexagon.CentralRangeChecker

private def readRat : Reader ℚ := fun c => do
  let (num, c) ← readInt c
  let (den, c) ← readNat c
  if den = 0 then none else some (mkRat num den, c)

private def readCut : Reader (Fin 3 × ℚ) := fun c => do
  let (ax, c) ← readNat c
  if h : ax < 3 then
    let (cut, c) ← readRat c
    return ((⟨ax, h⟩, cut), c)
  else none

private def unpackLeaf (d beta : Nat) : Leaf :=
  let cosHi := d % 256
  let d := d / 256
  let cosLo := d % 256
  let d := d / 256
  let rightLine := d % 45
  let leftLine := d / 45
  ⟨cosLo, cosHi, beta, leftLine, rightLine⟩

private def readCert (cuts : Array (Fin 3 × ℚ)) :
    Nat → Int → Cursor → Option (Certificate × Int × Cursor)
  | 0, _, _ => none
  | fuel + 1, prevBeta, c => do
      let (tag, c) ← readInt c
      if tag < 0 then
        let (db, c) ← readInt c
        let beta := prevBeta + db
        if beta < 0 then none
        else return (.leaf (unpackLeaf (-1 - tag).toNat beta.toNat), beta, c)
      else
        let (axis, cut) ← cuts[tag.toNat]?
        let (left, prevBeta, c) ← readCert cuts fuel prevBeta c
        let (right, prevBeta, c) ← readCert cuts fuel prevBeta c
        return (.split axis cut left right, prevBeta, c)

private def readAll : Reader Certificate := fun c => do
  let (cuts, c) ← readArray readCut c
  let (cert, _, c) ← readCert cuts (c.data.size + 1) 0 c
  return (cert, c)

@[no_expose] def decodeCertificate (p : Payload) : Certificate :=
  (parse p readAll).getD (.leaf ⟨0, 0, 0, 0, 0⟩)

end DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Codec

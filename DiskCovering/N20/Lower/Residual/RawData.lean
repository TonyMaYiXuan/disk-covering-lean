module

public import DiskCovering.Exact.Interval.Interval
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

/-! Lossless discrete representation of the supplied DCF forest after the
external compression layer has been removed.  The original ordered face
triples, coefficients, exact split rationals, node indices, reuse maps and
preceding-direct-source indices are retained.  Parsing is pure and rejects
unknown tags, nonpositive denominators, negative natural fields and trailing
data.  Parsing does not assert force validity or classification completeness.
-/

namespace DiskCovering.N20.Lower.Residual.Forest
open DiskCovering.Exact.Certificate.CompactStream

structure CycleCertificate where
  q : ℕ
  lambda : Array ℕ
  beta : Array ℤ
  cycle : Array ℤ
  deriving Repr, DecidableEq

inductive RawNode where
  | dual (certificate : CycleCertificate)
  | split (axis : ℕ) (mid : ℚ) (left right : ℕ)
  | empty
  | localLeaf (originalIndex : ℕ)
  deriving Repr, DecidableEq

structure RawRecord where
  boundary : ℕ
  faces : Array (ℕ × ℕ × ℕ)
  sourceIndex : ℕ
  reuse : Array ℕ
  nodes : Array RawNode
  deriving Repr, DecidableEq

def readTriple : Reader (ℕ × ℕ × ℕ) := fun c => do
  let (a,c) ← readNat c
  let (b,c) ← readNat c
  let (d,c) ← readNat c
  return ((a,b,d),c)

def readCycleCertificate : Reader CycleCertificate := fun c => do
  let (q,c) ← readNat c
  let (lambda,c) ← readArray readNat c
  let (beta,c) ← readArray readInt c
  let (cycle,c) ← readArray readInt c
  return (⟨q,lambda,beta,cycle⟩,c)

def readRawNode : Reader RawNode := fun c => do
  let (tag,c) ← readNat c
  match tag with
  | 0 =>
    let (cert,c) ← readCycleCertificate c
    return (.dual cert,c)
  | 1 =>
    let (axis,c) ← readNat c
    let (num,c) ← readInt c
    let (den,c) ← readNat c
    if den = 0 then none else do
      let (left,c) ← readNat c
      let (right,c) ← readNat c
      return (.split axis ((num : ℚ)/(den : ℚ)) left right,c)
  | 2 => return (.empty,c)
  | 3 =>
    let (index,c) ← readNat c
    return (.localLeaf index,c)
  | _ => none

def readRawRecord : Reader RawRecord := fun c => do
  let (B,c) ← readNat c
  let (faces,c) ← readArray readTriple c
  let (source,c) ← readNat c
  let (reuse,c) ← readArray readNat c
  let (nodes,c) ← readArray readRawNode c
  return (⟨B,faces,source,reuse,nodes⟩,c)

def RawRecord.shapeCheck (row : RawRecord) (index : ℕ) : Bool :=
  decide (12 ≤ row.boundary ∧ row.boundary ≤ 14 ∧
    row.faces.size = 38-row.boundary) &&
  row.faces.all (fun (a,b,c) => decide (a < 20 ∧ b < 20 ∧ c < 20 ∧
    a ≠ b ∧ a ≠ c ∧ b ≠ c)) &&
  (if row.reuse.isEmpty then decide (row.sourceIndex = index ∧ 0 < row.nodes.size)
    else decide (row.reuse.size = 20 ∧ row.sourceIndex < index ∧ row.nodes.isEmpty) &&
      row.reuse.all (fun i => decide (i < 20)))

end DiskCovering.N20.Lower.Residual.Forest

module

public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.Exact.Certificate.DecodedBlocks
public import DiskCovering.Exact.Certificate.IndexedListBlocks

@[expose] public section

namespace DiskCovering.N30.Lower.B16.OneEar

structure Shape where
  family : ℕ
  ordinal : ℕ
  flank : ℕ
  minShell : ℕ
  «prefix» : List ℕ
  backward : List ℕ

abbrev Choice := ℕ × ℕ × ℕ
abbrev Body := List Shape × List Choice

def Shape.valid (s : Shape) : Bool := decide (s.family<4 ∧ s.flank≤1 ∧ s.minShell≤12 ∧
  s.ordinal<([1765,880,2715,125] : List ℕ)[s.family]! ∧
  s.prefix.all (fun i=>decide (i≤2))=true ∧ s.backward.all (fun i=>decide (i≤2))=true)

def key (w : List ℕ) := w.foldl (fun a i=>3*a+i) 1

def Shape.matches (s : Shape) (tight : Bool) (k d : ℕ) (w : List ℕ) (flip : Bool) : Bool :=
  let v:=if flip then w.reverse else w
  decide (s.family/2=(if tight then 1 else 0) ∧ d=s.flank ∧ (flip=true → d=0) ∧
    s.minShell≤k ∧ (s.family%2=1 → k=s.minShell) ∧
    v.take s.prefix.length=s.prefix ∧ v.reverse.take s.backward.length=s.backward)


abbrev ReadCS (α : Type) := StateT Exact.Certificate.CompactStream.Cursor Option α

def readShapeCS : ReadCS Shape := do
  return ⟨←Exact.Certificate.CompactStream.readNat,←Exact.Certificate.CompactStream.readNat,
    ←Exact.Certificate.CompactStream.readNat,←Exact.Certificate.CompactStream.readNat,
    ←Exact.Certificate.CompactStream.readList Exact.Certificate.CompactStream.readNat,
    ←Exact.Certificate.CompactStream.readList Exact.Certificate.CompactStream.readNat⟩

def readChoiceCS : ReadCS Choice := do
  return (←Exact.Certificate.CompactStream.readNat,←Exact.Certificate.CompactStream.readNat,
    ←Exact.Certificate.CompactStream.readNat)

def decodeCS (code : Exact.Certificate.CompactStream.Payload) :=
  Exact.Certificate.CompactStream.parse code (show ReadCS Body from do
    return (←Exact.Certificate.CompactStream.readList readShapeCS,
      ←Exact.Certificate.CompactStream.readList readChoiceCS))


def readChoiceDeltaListCS (n : Nat) (pw : Nat) (acc : List Choice) (c : Exact.Certificate.CompactStream.Cursor) :
    Option (List Choice × Exact.Certificate.CompactStream.Cursor) :=
  match n with
  | 0 => some (acc.reverse, c)
  | n + 1 => do
    let (dw, c) ← Exact.Certificate.CompactStream.readNat c
    let (pr, c) ← Exact.Certificate.CompactStream.readNat c
    let (cp, c) ← Exact.Certificate.CompactStream.readNat c
    let w := pw + dw
    readChoiceDeltaListCS n w ((w, pr, cp) :: acc) c

def decodeDeltaCS (code : Exact.Certificate.CompactStream.Payload) :=
  Exact.Certificate.CompactStream.parse code (show ReadCS Body from fun c => do
    let (ss, c) ← Exact.Certificate.CompactStream.readList readShapeCS c
    let (n, c) ← Exact.Certificate.CompactStream.readNat c
    let (cs_, c) ← readChoiceDeltaListCS n 0 [] c
    return ((ss, cs_), c))

end DiskCovering.N30.Lower.B16.OneEar

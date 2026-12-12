module

public import DiskCovering.N30.Root.Comparison
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Base16.OriginalText

open DiskCovering.Exact.Certificate

def naturals (s : String) : List Nat :=
  (((s.replace "[" "").replace "]" "").splitOn ",").filterMap fun item=>item.trimAscii.toString.toNat?

def vectors (s : String) : List (List Nat) :=
  if s="[]" then [] else (s.splitOn "], [").map naturals

def body (source label : String) : String :=
  let suffix:=(source.splitOn ("\n"++label)).getD 1 ""
  (suffix.splitOn "\n").getD 0 ""

structure ChunkedPayload where
  size : Nat
  chunks : Array CompactStream.Payload
  deriving Repr

def ChunkedPayload.decode (p : ChunkedPayload) : Option (Array Int) := do
  let mut out := Array.emptyWithCapacity p.size
  for c in p.chunks do
    let xs ← c.decode
    out := out ++ xs
  if out.size == p.size then some out else none

def joinChunks (ps : Array ChunkedPayload) : ChunkedPayload :=
  ⟨ps.foldl (fun s p => s + p.size) 0, ps.foldl (fun acc p => acc ++ p.chunks) #[]⟩

def parseChunked {α : Type} (p : ChunkedPayload) (read : CompactStream.Reader α) : Option α := do
  let data ← p.decode
  let (a, c) ← read ⟨data, 0⟩
  if c.offset == data.size then some a else none

def decodeWords (p : CompactStream.Payload) : List (List Nat) :=
  (CompactStream.parse p (CompactStream.readList (CompactStream.readList CompactStream.readNat))).getD []

end DiskCovering.N30.Lower.B17.Base16.OriginalText

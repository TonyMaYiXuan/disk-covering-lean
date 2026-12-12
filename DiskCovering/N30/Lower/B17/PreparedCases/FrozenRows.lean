module

public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.VariantCodec
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B17.PreparedCases.FrozenRows
open B16Profile.PathNet.Classification.SixteenProfile.Net Classification.B16Profile.PathNet.SixteenProfile.Net

def readArrayN (n : Nat) : DiskCovering.Exact.Certificate.CompactStream.Reader (Array Int) := fun c =>
  if _h : c.offset + n ≤ c.data.size then
    some (c.data.extract c.offset (c.offset + n), { c with offset := c.offset + n })
  else
    none

def readRecordStream : DiskCovering.Exact.Certificate.CompactStream.Reader Record := fun c => do
  let (k, c) ← DiskCovering.Exact.Certificate.CompactStream.readNat c
  let (xs, c) ← readArrayN 336 c
  return (⟨k, xs⟩, c)

def readMappingStream : DiskCovering.Exact.Certificate.CompactStream.Reader Mapping := fun c => do
  let (a, c) ← DiskCovering.Exact.Certificate.CompactStream.readNat c
  let (b, c) ← DiskCovering.Exact.Certificate.CompactStream.readNat c
  let (k, c) ← DiskCovering.Exact.Certificate.CompactStream.readNat c
  let (f, c) ← DiskCovering.Exact.Certificate.CompactStream.readNat c
  let (idxs, c) ← readArrayN 237 c
  return (⟨a, b, ⟨k % 16, Nat.mod_lt _ (by decide)⟩, f != 0, idxs⟩, c)

def stressStream (p : DiskCovering.Exact.Certificate.CompactStream.Payload) : List Record :=
  (DiskCovering.Exact.Certificate.CompactStream.parse p
    (DiskCovering.Exact.Certificate.CompactStream.readList readRecordStream)).getD []

def orbitStream (p : DiskCovering.Exact.Certificate.CompactStream.Payload) : List Mapping :=
  (DiskCovering.Exact.Certificate.CompactStream.parse p
    (DiskCovering.Exact.Certificate.CompactStream.readList readMappingStream)).getD []

end DiskCovering.N30.Lower.B17.PreparedCases.FrozenRows

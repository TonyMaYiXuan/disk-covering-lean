module

public import DiskCovering.N30.Lower.B18.K9.Shell.Pairs.Partition
public import DiskCovering.N30.Lower.B18.K9.Shell.Balanced.Atlas
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N30.Lower.B18.K9.Shell.Pairs.Partition
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Pairs.B18Actual.NinePair

def build (row : String) : Nat×DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCornerPrice.Band := match Planar.Phases.B18Actual.PhaseTree.integer row with
  | [index,sl,sh,ch]=>
    let i:=max 1 index.toNat
    let n:=2^(Nat.log2 i)
    let j:=i-n
    (index.toNat,⟨(3.1416:ℚ)*j/n,(3.1416:ℚ)*(j+1)/n,(sl:ℚ)/10^7,(sh:ℚ)/10^7,(ch:ℚ)/10^7⟩)
  | _=>default

def readBandCS : Exact.Certificate.CompactStream.Reader (Nat × DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCornerPrice.Band) := fun c => do
  let (index, c) ← Exact.Certificate.CompactStream.readNat c
  let (sl, c) ← Exact.Certificate.CompactStream.readInt c
  let (sh, c) ← Exact.Certificate.CompactStream.readInt c
  let (ch, c) ← Exact.Certificate.CompactStream.readInt c
  let i := max 1 index
  let n := 2 ^ (Nat.log2 i)
  let j := i - n
  return ((index, ⟨(3.1416:ℚ)*j/n, (3.1416:ℚ)*(j+1)/n, (sl:ℚ)/10^7, (sh:ℚ)/10^7, (ch:ℚ)/10^7⟩), c)

def decodeBandsCS (p : Exact.Certificate.CompactStream.Payload) : List (Nat × DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCornerPrice.Band) :=
  (Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readBandCS)).getD []

end DiskCovering.N30.Lower.B18.K9.Shell.Pairs.B18Actual.NinePair

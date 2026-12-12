module

public import DiskCovering.N30.Lower.B15.Annulus.WordDomain
meta import DiskCovering.N30.Lower.B15.Annulus.WordDomain
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B15.Annulus.Choices8

def payload : Exact.Certificate.CompactStream.Payload := ⟨9, r"00C1&3IqTN3JMAe00AHhAOHXW380^:Z$NAf00"⟩

set_option maxRecDepth 100000 in
theorem accepted : choicesOK 8 payload=true := by native_decide

attribute [irreducible] payload
end DiskCovering.N30.Lower.B15.Annulus.Choices8

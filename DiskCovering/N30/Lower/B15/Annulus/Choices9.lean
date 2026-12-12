module

public import DiskCovering.N30.Lower.B15.Annulus.WordDomain
meta import DiskCovering.N30.Lower.B15.Annulus.WordDomain
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B15.Annulus.Choices9

def payload : Exact.Certificate.CompactStream.Payload := ⟨157, r"0^8S*009A/2L/NIL..QB05e2I!T:b@!;vbr+96,haKIo4&GxYX0KXkqpV.DYhzJ4!tJ059p+Jb8$okR(5GgWd0&u]f7riL:,NXS%m7Z4]KB,seK=/b$IthV.000*"⟩

set_option maxRecDepth 100000 in
theorem accepted : choicesOK 9 payload=true := by native_decide

attribute [irreducible] payload
end DiskCovering.N30.Lower.B15.Annulus.Choices9

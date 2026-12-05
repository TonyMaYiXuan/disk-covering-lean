module

public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportCensus
public import DiskCovering.N27.Lower.Residual.SupportTableCodec

@[expose] public section

namespace DiskCovering.N27.Residual.B15TenSupportCensus.Compact
open PhaseClosure.CompactSourcesCodec

def decode (text : String) : Option Table := do
  let (codes,orbits) ← parseCompressed SupportTableCodec.keyDocument text
  let table : Table := ⟨codes,orbits⟩
  if table.formatCheck then some table else none

end DiskCovering.N27.Residual.B15TenSupportCensus.Compact

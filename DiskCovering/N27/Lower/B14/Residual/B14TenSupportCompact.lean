module

public import DiskCovering.N27.Lower.B14.Residual.B14TenSupportCensus
public import DiskCovering.N27.Lower.Residual.SupportTableCodec

@[expose] public section

namespace DiskCovering.N27.Residual.B14TenSupportCensus.Compact
open PhaseClosure.CompactSourcesCodec

def relabel : Parser B14TenRelabel.Data := do
  pure ⟨← bool, ← fin 14, ← bool, ← fin 10⟩

def caseValue : Parser Case := do
  match ← nat with
  | 0 => pure .invalid
  | 1 =>
      let id ← fin 659
      let r ← relabel
      let sm ← SupportTableCodec.finiteMap 10 (by decide)
      let centerVec := Vector.ofFn (SupportTableCodec.centers (B14TenRelabel.owner r) sm)
      let center := centerVec.get
      pure (.source id r center (SupportTableCodec.imagesTable (by decide) (B14TenSources.data id) center).get)
  | 2 => return .survivor (← fin 18) (← relabel)
  | _ => reject

def decode (text : String) : Option Table := do
  let (cases,codes,orbits) ← parseCompressed (SupportTableCodec.poolDocument caseValue) text
  let table : Table := ⟨cases,codes,orbits⟩
  if table.formatCheck then some table else none

end DiskCovering.N27.Residual.B14TenSupportCensus.Compact

module

public import DiskCovering.N20.Configuration
public import DiskCovering.N20.Lower.Classification.OrderedRealization
public import DiskCovering.N20.Lower.Classification.NormalForms.Matching

@[expose] public section

/-! Stable end-to-end interface for this exact 198-variable root and these
actual 64,432 full target networks. The census output is real geometric
data, distinct from every pure discrete certificate. It names a literal
target and its complete physical realization with true ordered anchors;
it does not assume a successful force/domain check or a lower bound.
-/

namespace DiskCovering.N20.Lower.Classification.ProofInterface

open DiskCovering.N20.Lower.Classification LiteralTransport NormalForms Residual.Forest

structure CensusOutput (D : DiskCovering.N20.Lower.Classification.Data radius) where
  dimension : ℕ
  index : ℕ
  row : RawRecord
  actual_row : NormalForms.Matching.targets[index]?=some row
  valid : row.ValidAt dimension
  realized : OrderedRealization (networkAt dimension row valid) D.workingRadius

/-- Complete continuous-to-finite census, to be constructed from the actual
cover's supported core, caps, fans, origin disk and literal transport. -/
def CensusGoal : Prop := ∀ D : DiskCovering.N20.Lower.Classification.Data radius,Nonempty (CensusOutput D)

end DiskCovering.N20.Lower.Classification.ProofInterface

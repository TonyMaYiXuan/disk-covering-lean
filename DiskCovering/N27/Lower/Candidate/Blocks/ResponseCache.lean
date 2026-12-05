module

public import DiskCovering.N27.Lower.Candidate.ResponseData
public import DiskCovering.Exact.Certificate.FiniteTable

@[expose] public section

namespace DiskCovering.N27.Candidate.ResponseData

open scoped Matrix BigOperators
open _root_.DiskCovering.Interval

open FiniteTable

@[noinline] def yTable : FiniteMatrix ℚ 48 48 := materialize inverseProposal
@[noinline] def tTable : FiniteMatrix ℚ 48 15 := materialize responseProposal

theorem yRead : yTable.get = inverseProposal := materialize_get _
theorem tRead : tTable.get = responseProposal := materialize_get _

def WeightAt (e : Rod) : Prop := weightMid e - delta ≤ (ActualStress.weightBounds e).lo ∧
    (ActualStress.weightBounds e).hi ≤ weightMid e + delta

instance (e : Rod) : Decidable (WeightAt e) := by unfold WeightAt; infer_instance

end DiskCovering.N27.Candidate.ResponseData

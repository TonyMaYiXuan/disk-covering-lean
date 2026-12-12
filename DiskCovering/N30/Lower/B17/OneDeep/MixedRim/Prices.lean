module

public import DiskCovering.N30.Lower.B17.OneDeep.MixedRim.Check
meta import DiskCovering.N30.Lower.B17.OneDeep.MixedRim.Check

@[expose] public section

namespace DiskCovering.N30.Lower.B17.OneDeep.MixedRim.Rate
open Eleven.Scalar

theorem single : check 1 1 (973/1000) 8 (Q-1) Q=true:=by native_decide
theorem shared : check 2 0 (701/500) 8 (Q-1) Q=true:=by native_decide

end DiskCovering.N30.Lower.B17.OneDeep.MixedRim.Rate

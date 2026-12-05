module

public import DiskCovering.N27.Lower.B17.Area17.BalancedSourcesData
meta import DiskCovering.N27.Lower.B17.Area17.BalancedSourcesData

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.BalancedSourcesCheck

open Posterior.PathCycle
open BalancedSourcesData

theorem checked0 : cycles0.all certified=true := by native_decide

theorem checked1 : cycles1.all certified=true := by native_decide

theorem checked2 : cycles2.all certified=true := by native_decide

end DiskCovering.N27.Classification.Area17.BalancedSourcesCheck

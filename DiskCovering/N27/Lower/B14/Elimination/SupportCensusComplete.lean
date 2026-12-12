module

public import DiskCovering.N27.Lower.B14.Elimination.Bundle00
meta import DiskCovering.N27.Lower.B14.Elimination.Bundle00

@[expose] public section


/-! Complete finite B14 support classification, including folded cycles.
Physical incidence and network exclusion are established by separate bridges. -/
namespace DiskCovering.N27.Lower.B14.Elimination.Residual.B14SupportCensus

set_option maxRecDepth 100000 in
theorem all_blocks_checked : ∀ block : Fin 16, checkBlock block = true := by
  native_decide

/-- Every valid support cycle is an actual representative up to one owner
rotation/reflection and one shell-cycle relabeling. -/
theorem all_supports_represented {u : Support} (hu : Valid u) : Represented u :=
  represented_of_blocks all_blocks_checked hu

end DiskCovering.N27.Lower.B14.Elimination.Residual.B14SupportCensus

module

public import DiskCovering.Proof.Optimality
public import DiskCovering.N30.Root.Radius
import DiskCovering.N30.Lower.Residual.Complete

/-! Unified five-kernel lower-bound entrypoint for 30 disks. -/
namespace DiskCovering.N30.Lower
open Root (radius)
open DiskCovering.Proof (NoStrictCover)

/-- Every strict thirty-site competitor is excluded by the five-kernel residual lower bound. -/
public theorem no_strict_cover : NoStrictCover 30 radius :=
  Residual.Complete.no_strict_cover

end DiskCovering.N30.Lower

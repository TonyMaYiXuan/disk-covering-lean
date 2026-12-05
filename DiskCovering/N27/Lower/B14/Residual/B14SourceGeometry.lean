module

public import DiskCovering.N27.Lower.B14.Residual.B14SupportGraph
public import DiskCovering.N27.Lower.B14.Residual.B14NetworkData

@[expose] public section

/-! The first original B14 energy certificate uses the same ordered graph
as the first support representative, including all face and anchor rods. -/
namespace DiskCovering.N27.Residual.B14SupportGraph

theorem first_source_geometry :
    geometry (B14SupportCensus.representatives 0) = B14Network.geometry := by
  decide +kernel

end DiskCovering.N27.Residual.B14SupportGraph

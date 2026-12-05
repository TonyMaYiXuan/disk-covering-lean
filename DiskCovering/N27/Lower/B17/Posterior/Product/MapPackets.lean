module

public import DiskCovering.N27.Lower.B17.Posterior.Product.MapPackets.Group000
public import DiskCovering.N27.Lower.B17.Posterior.Product.MapPackets.Group001
public import DiskCovering.N27.Lower.B17.Posterior.Product.MapPackets.Group002

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.MapPackets

theorem valid : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 0 1155 :=
  (Ranges.append DiskCovering.N27.Posterior.Product.MapPackets.Group000.valid (Ranges.append DiskCovering.N27.Posterior.Product.MapPackets.Group001.valid DiskCovering.N27.Posterior.Product.MapPackets.Group002.valid))

theorem each (i : Fin 1155) : DiskCovering.N27.Posterior.Product.MapInputs.packetAt i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Posterior.Product.MapPackets

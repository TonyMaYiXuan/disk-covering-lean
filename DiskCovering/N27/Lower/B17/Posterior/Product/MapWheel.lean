module

public import DiskCovering.N27.Lower.B17.Posterior.Product.MapWheel.Group000

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.MapWheel

theorem valid : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.wheelAt 0 12 :=
  DiskCovering.N27.Posterior.Product.MapWheel.Group000.valid

theorem each (i : Fin 12) : DiskCovering.N27.Posterior.Product.MapInputs.wheelAt i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Posterior.Product.MapWheel

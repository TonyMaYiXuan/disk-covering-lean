module

public import DiskCovering.N27.Lower.B16.Posterior.Product.Bundle01
meta import DiskCovering.N27.Lower.B16.Posterior.Product.Bundle01
public import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges

@[expose] public section

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Part03Batch

private theorem checkedAll : Residual.Posterior.Product.Ranges.Valid (DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.coreAt DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first) 3205 4808 :=
  Residual.Posterior.Product.Ranges.ofCheck 3205 1603 (by native_decide)

end DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Part03Batch
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Group006

theorem valid : Residual.Posterior.Product.Ranges.Valid (DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.coreAt DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first) 3205 3731 :=
  fun i _ _ => DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Part03Batch.checkedAll i (by omega) (by omega)

end DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Group006
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Group007

theorem valid : Residual.Posterior.Product.Ranges.Valid (DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.coreAt DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first) 3731 4282 :=
  fun i _ _ => DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Part03Batch.checkedAll i (by omega) (by omega)

end DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Group007
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Group008

theorem valid : Residual.Posterior.Product.Ranges.Valid (DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.coreAt DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first) 4282 4808 :=
  fun i _ _ => DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Part03Batch.checkedAll i (by omega) (by omega)

end DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Group008
end

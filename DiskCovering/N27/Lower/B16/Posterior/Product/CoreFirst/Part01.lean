module

public import DiskCovering.N27.Lower.B16.Posterior.Product.Bundle01
meta import DiskCovering.N27.Lower.B16.Posterior.Product.Bundle01
public import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges

@[expose] public section

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Part01Batch

private theorem checkedAll : Residual.Posterior.Product.Ranges.Valid (DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.coreAt DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first) 5884 6435 :=
  Residual.Posterior.Product.Ranges.ofCheck 5884 551 (by native_decide)

end DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Part01Batch
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Group011

theorem valid : Residual.Posterior.Product.Ranges.Valid (DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.coreAt DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first) 5884 6435 :=
  fun i _ _ => DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Part01Batch.checkedAll i (by omega) (by omega)

end DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Group011
end

module

public import DiskCovering.N27.Lower.B16.Posterior.Product.Bundle01
meta import DiskCovering.N27.Lower.B16.Posterior.Product.Bundle01
public import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges

@[expose] public section

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Part04Batch

private theorem checkedAll : Residual.Posterior.Product.Ranges.Valid (DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.coreAt DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first) 4808 5884 :=
  Residual.Posterior.Product.Ranges.ofCheck 4808 1076 (by native_decide)

end DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Part04Batch
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Group009

theorem valid : Residual.Posterior.Product.Ranges.Valid (DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.coreAt DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first) 4808 5358 :=
  fun i _ _ => DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Part04Batch.checkedAll i (by omega) (by omega)

end DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Group009
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Group010

theorem valid : Residual.Posterior.Product.Ranges.Valid (DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.coreAt DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first) 5358 5884 :=
  fun i _ _ => DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Part04Batch.checkedAll i (by omega) (by omega)

end DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Group010
end

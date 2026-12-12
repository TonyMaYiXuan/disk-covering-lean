module

public import DiskCovering.N27.Lower.B16.Posterior.Product.Bundle01
meta import DiskCovering.N27.Lower.B16.Posterior.Product.Bundle01
public import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges

@[expose] public section

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Part00Batch

private theorem checkedAll : Residual.Posterior.Product.Ranges.Valid (DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.coreAt DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first) 0 1602 :=
  Residual.Posterior.Product.Ranges.ofCheck 0 1602 (by native_decide)

end DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Part00Batch
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Group000

theorem valid : Residual.Posterior.Product.Ranges.Valid (DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.coreAt DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first) 0 526 :=
  fun i _ _ => DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Part00Batch.checkedAll i (by omega) (by omega)

end DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Group000
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Group001

theorem valid : Residual.Posterior.Product.Ranges.Valid (DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.coreAt DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first) 526 1052 :=
  fun i _ _ => DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Part00Batch.checkedAll i (by omega) (by omega)

end DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Group001
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Group002

theorem valid : Residual.Posterior.Product.Ranges.Valid (DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.coreAt DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first) 1052 1602 :=
  fun i _ _ => DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Part00Batch.checkedAll i (by omega) (by omega)

end DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Group002
end

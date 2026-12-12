module

public import DiskCovering.N27.Lower.B16.Posterior.Product.Bundle01
meta import DiskCovering.N27.Lower.B16.Posterior.Product.Bundle01
public import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges

@[expose] public section

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Part02Batch

private theorem checkedAll : Residual.Posterior.Product.Ranges.Valid (DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.coreAt DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first) 1602 3205 :=
  Residual.Posterior.Product.Ranges.ofCheck 1602 1603 (by native_decide)

end DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Part02Batch
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Group003

theorem valid : Residual.Posterior.Product.Ranges.Valid (DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.coreAt DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first) 1602 2129 :=
  fun i _ _ => DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Part02Batch.checkedAll i (by omega) (by omega)

end DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Group003
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Group004

theorem valid : Residual.Posterior.Product.Ranges.Valid (DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.coreAt DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first) 2129 2679 :=
  fun i _ _ => DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Part02Batch.checkedAll i (by omega) (by omega)

end DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Group004
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Group005

theorem valid : Residual.Posterior.Product.Ranges.Valid (DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.coreAt DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first) 2679 3205 :=
  fun i _ _ => DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Part02Batch.checkedAll i (by omega) (by omega)

end DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.CoreB16First.Group005
end

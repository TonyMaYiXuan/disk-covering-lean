module

public import DiskCovering.N27.Lower.B15.K10.Single.Words.Part00
public import DiskCovering.N27.Lower.B15.K10.Single.Words.Part01

@[expose] public section

open DiskCovering.N27.Lower.Residual.Posterior.Product

namespace DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.Words

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.atWord 0 2967 :=
  (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B15.K10.Single.Words.Classification.B15SingleTen.Group000.valid (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B15.K10.Single.Words.Classification.B15SingleTen.Group001.valid DiskCovering.N27.Lower.B15.K10.Single.Words.Classification.B15SingleTen.Group002.valid)) (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B15.K10.Single.Words.Classification.B15SingleTen.Group003.valid (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B15.K10.Single.Words.Classification.B15SingleTen.Group004.valid DiskCovering.N27.Lower.B15.K10.Single.Words.Classification.B15SingleTen.Group005.valid)))

theorem each (i : Fin 2967) : DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.atWord i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.Words

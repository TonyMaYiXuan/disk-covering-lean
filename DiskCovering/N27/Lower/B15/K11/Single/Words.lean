module

public import DiskCovering.N27.Lower.B15.K11.Single.Words.Part00
public import DiskCovering.N27.Lower.B15.K11.Single.Words.Part01
public import DiskCovering.N27.Lower.B15.K11.Single.Words.Part02
public import DiskCovering.N27.Lower.B15.K11.Single.Words.Part03

@[expose] public section

open DiskCovering.N27.Lower.Residual.Posterior.Product

namespace DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven.Words

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven.atWord 0 12088 :=
  (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group000.valid DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group001.valid) (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group002.valid (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group003.valid DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group004.valid))) (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group005.valid DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group006.valid) (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group007.valid (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group008.valid DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group009.valid)))) (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group010.valid DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group011.valid) (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group012.valid (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group013.valid DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group014.valid))) (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group015.valid (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group016.valid DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group017.valid)) (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group018.valid (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group019.valid DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group020.valid)))))

theorem each (i : Fin 12088) : DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven.atWord i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven.Words

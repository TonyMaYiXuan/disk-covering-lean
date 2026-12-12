module

public import DiskCovering.N27.Lower.B15.K10.Single.Columns.Part00
public import DiskCovering.N27.Lower.B15.K10.Single.Columns.Part01
public import DiskCovering.N27.Lower.B15.K10.Single.Domains.Group000
public import DiskCovering.N27.Lower.B15.K10.Single.Domains.Group001
public import DiskCovering.N27.Lower.B15.K10.Single.Formats.Part00
public import DiskCovering.N27.Lower.B15.K10.Single.Formats.Part01
public import DiskCovering.N27.Lower.B15.K10.Single.Formats.Part02
public import DiskCovering.N27.Lower.B15.K10.Single.Formats.Part03
public import DiskCovering.N27.Lower.B15.K10.Single.Formats.Part04
public import DiskCovering.N27.Lower.B15.K10.Single.Formats.Part05
public import DiskCovering.N27.Lower.B15.K10.Single.Maps.Part00
public import DiskCovering.N27.Lower.B15.K10.Single.Maps.Part01
public import DiskCovering.N27.Lower.B15.K10.Single.Bundle00
meta import DiskCovering.N27.Lower.B15.K10.Single.Bundle00
public import DiskCovering.Exact.Certificate.FiniteRangeCheck
meta import DiskCovering.N27.Lower.B15.OneDeep.Bundle00

@[expose] public section

section


namespace DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.Columns

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.atColumn 0 8008 :=
  (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B15.K10.Single.Columns.Classification.B15SingleTen.Group000.valid (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B15.K10.Single.Columns.Classification.B15SingleTen.Group001.valid DiskCovering.N27.Lower.B15.K10.Single.Columns.Classification.B15SingleTen.Group002.valid)) (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B15.K10.Single.Columns.Classification.B15SingleTen.Group003.valid DiskCovering.N27.Lower.B15.K10.Single.Columns.Classification.B15SingleTen.Group004.valid) (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B15.K10.Single.Columns.Classification.B15SingleTen.Group005.valid DiskCovering.N27.Lower.B15.K10.Single.Columns.Classification.B15SingleTen.Group006.valid))) (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B15.K10.Single.Columns.Classification.B15SingleTen.Group007.valid (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B15.K10.Single.Columns.Classification.B15SingleTen.Group008.valid DiskCovering.N27.Lower.B15.K10.Single.Columns.Classification.B15SingleTen.Group009.valid)) (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B15.K10.Single.Columns.Classification.B15SingleTen.Group010.valid DiskCovering.N27.Lower.B15.K10.Single.Columns.Classification.B15SingleTen.Group011.valid) (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B15.K10.Single.Columns.Classification.B15SingleTen.Group012.valid DiskCovering.N27.Lower.B15.K10.Single.Columns.Classification.B15SingleTen.Group013.valid))))

theorem each (i : Fin 8008) : DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.atColumn i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.Columns
end

section


namespace DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.Domains

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.atDomain 0 1024 :=
  (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B15.K10.Single.Domains.Classification.B15SingleTen.Group000.valid DiskCovering.N27.Lower.B15.K10.Single.Domains.Classification.B15SingleTen.Group001.valid)

theorem each (i : Fin 1024) : DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.atDomain i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.Domains
end

section


namespace DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.Formats

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.atFormat 0 2967 :=
  (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B15.K10.Single.Formats.Classification.B15SingleTen.Group000.valid (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B15.K10.Single.Formats.Classification.B15SingleTen.Group001.valid DiskCovering.N27.Lower.B15.K10.Single.Formats.Classification.B15SingleTen.Group002.valid)) (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B15.K10.Single.Formats.Classification.B15SingleTen.Group003.valid (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B15.K10.Single.Formats.Classification.B15SingleTen.Group004.valid DiskCovering.N27.Lower.B15.K10.Single.Formats.Classification.B15SingleTen.Group005.valid)))

theorem each (i : Fin 2967) : DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.atFormat i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.Formats
end

section


namespace DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.Maps

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.atMap 0 3709 :=
  (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B15.K10.Single.Maps.Classification.B15SingleTen.Group000.valid (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B15.K10.Single.Maps.Classification.B15SingleTen.Group001.valid DiskCovering.N27.Lower.B15.K10.Single.Maps.Classification.B15SingleTen.Group002.valid)) (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B15.K10.Single.Maps.Classification.B15SingleTen.Group003.valid DiskCovering.N27.Lower.B15.K10.Single.Maps.Classification.B15SingleTen.Group004.valid) (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B15.K10.Single.Maps.Classification.B15SingleTen.Group005.valid DiskCovering.N27.Lower.B15.K10.Single.Maps.Classification.B15SingleTen.Group006.valid)))

theorem each (i : Fin 3709) : DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.atMap i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.Maps
end

section
namespace DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen

@[no_expose] def checkWordRange (first width : Nat) : Bool :=
  OneDeep.Classification.B15SingleWordChecks.checkOn (by decide) actual DiskCovering.N27.Lower.B15.K10.Classification.B15TenOrderedSupportData.targets
    OneDeep.Data.Classification.B15OneDeepData.Ten.actual first width

theorem checkWordRange_eq (first width : Nat) :
    checkWordRange first width = DiskCovering.Exact.Certificate.FiniteRangeCheck.check atWord first width := by
  rw [checkWordRange, OneDeep.Classification.B15SingleWordChecks.checkOn_eq]
  apply congrArg (fun f => DiskCovering.Exact.Certificate.FiniteRangeCheck.check f first width)
  funext i
  simp only [atWord, DiskCovering.N27.Lower.Classification.OrderedSupportCatalogue.Table.word, DiskCovering.N27.Lower.B15.K10.Classification.B15TenOrderedSupportData.targets_binding,
    OneDeep.Data.Classification.B15OneDeepData.Ten.clauses, OneDeep.Data.Classification.B15OneDeepData.Ten.domains]

end DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen
end

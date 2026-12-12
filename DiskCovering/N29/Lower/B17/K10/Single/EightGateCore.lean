module

public import DiskCovering.N29.Lower.B17.K10.Single.WeightedWindows
public import DiskCovering.N29.Lower.B17.K10.Single.EightSupport
public import DiskCovering.N29.Lower.B17.K10.Single.WeightedPhysical

@[expose] public section

section
section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight
open DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleWeighted

def scheme : Scheme:=⟨Support.rate,Support.eta,Support.sharp,2484265/100000,Support.roof,
  by norm_num [Support.rate,Support.eta],Support.segment,Support.regular⟩
abbrev priced := DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleWeighted.priced scheme
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight
end

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight
abbrev target:=scheme.target
abbrev verified:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleWeighted.verified scheme
abbrev closedPrice:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleWeighted.closedPrice scheme
abbrev closedPriceTable:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleWeighted.closedPriceTable scheme
abbrev closedPrice_eq_table:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleWeighted.closedPrice_eq_table scheme
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight
end

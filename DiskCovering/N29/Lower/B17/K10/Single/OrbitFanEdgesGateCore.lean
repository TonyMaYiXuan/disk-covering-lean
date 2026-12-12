module

public import DiskCovering.N29.Lower.B17.K10.Single.NineSupport
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansLedger
meta import DiskCovering.N29.Lower.B17.K10.Single.NineSupport
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansLedger

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFanEdges
open Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleWeighted
def rate : ℚ:=463/50
def sharp : ℚ:=2311/1000
theorem ordinary : DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleNine.uniformAt rate sharp ⟨0,1⟩ 16=true:=by native_decide
def scheme : Scheme:=⟨rate,eta,sharp,22,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleNine.roof,by norm_num [rate,eta],DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleNine.segment,
  DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleNine.regularAt rate sharp ordinary⟩
abbrev priced:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleWeighted.priced scheme
abbrev verified:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleWeighted.verified scheme
abbrev closedPrice:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleWeighted.closedPrice scheme
abbrev closedPriceTable:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleWeighted.closedPriceTable scheme
abbrev closedPrice_eq_table:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleWeighted.closedPrice_eq_table scheme
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFanEdges
end

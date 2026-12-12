module

public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Eleven.Tips.Part00
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Eleven.Tips.Part01
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Eleven.Tips.Part02

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Eleven.Tips.Ear11TipsBank
def bank := Exact.Certificate.IndexedBlocks.flattenCheckedLists (DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.check 11) [DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Eleven.Tips.Ear11TipsBankPart00.bank,DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Eleven.Tips.Ear11TipsBankPart01.bank,DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Eleven.Tips.Ear11TipsBankPart02.bank]
attribute [irreducible] bank

end DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Eleven.Tips.Ear11TipsBank

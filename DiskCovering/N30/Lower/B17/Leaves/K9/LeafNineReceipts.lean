module

public import DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.RestoredPrices.Block000
public import DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.RestoredPrices.Block001
public import DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.RestoredPrices.Block002
public import DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.RestoredPrices.Block003
public import DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.Tariffs

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineReceipts
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff

theorem ring (i : Fin 4) {s : Source} (h : s∈(DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.words 9 i.val).map (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.ringSource 9 i.val))
    (M : Mount s) : False := by
  fin_cases i
  · exact Certificates.RestoredPrices.LeafNineR0.eliminates h M
  · exact Certificates.RestoredPrices.LeafNineR1.eliminates h M
  · exact Certificates.RestoredPrices.LeafNineR2.eliminates h M
  · exact Certificates.RestoredPrices.LeafNineR3.eliminates h M

theorem short (i : Fin 17) {s : Source} (h : s∈DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.shortSources i.val)
    (M : Mount s) : False := by
  fin_cases i
  · exact Certificates.LeafNineT0.eliminates h M
  · exact Certificates.LeafNineT1.eliminates h M
  · exact Certificates.LeafNineT2.eliminates h M
  · exact Certificates.LeafNineT3.eliminates h M
  · exact Certificates.LeafNineT4.eliminates h M
  · exact Certificates.LeafNineT5.eliminates h M
  · exact Certificates.LeafNineT6.eliminates h M
  · exact Certificates.LeafNineT7.eliminates h M
  · exact Certificates.LeafNineT8.eliminates h M
  · exact Certificates.LeafNineT9.eliminates h M
  · exact Certificates.LeafNineT10.eliminates h M
  · exact Certificates.LeafNineT11.eliminates h M
  · exact Certificates.LeafNineT12.eliminates h M
  · exact Certificates.LeafNineT13.eliminates h M
  · exact Certificates.LeafNineT14.eliminates h M
  · exact Certificates.LeafNineT15.eliminates h M
  · exact Certificates.LeafNineT16.eliminates h M

end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineReceipts

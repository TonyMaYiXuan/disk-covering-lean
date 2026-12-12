module

public import DiskCovering.N30.Lower.B17.Leaves.K10.Certificates.RestoredPrices.Block000
public import DiskCovering.N30.Lower.B17.Leaves.K10.Certificates.RestoredPrices.Block001
public import DiskCovering.N30.Lower.B17.Leaves.K10.Certificates.RestoredPrices.Block002
public import DiskCovering.N30.Lower.B17.Leaves.K10.Certificates.RestoredPrices.Block003
public import DiskCovering.N30.Lower.B17.Leaves.K10.Certificates.Tariffs.Block000
public import DiskCovering.N30.Lower.B17.Leaves.K10.Certificates.Tariffs.Block001
public import DiskCovering.N30.Lower.B17.Leaves.K10.Certificates.Tariffs.Block002

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenReceipts
open K9.LeafNineTariff

theorem ring (i : Fin 4) {s : Source} (h : s∈DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenWords.rings i.val)
    (M : Mount s) : False := by
  fin_cases i
  · exact Certificates.RestoredPrices.LeafTenR0.eliminates h M
  · exact Certificates.RestoredPrices.LeafTenR1.eliminates h M
  · exact Certificates.RestoredPrices.LeafTenR2.eliminates h M
  · exact Certificates.RestoredPrices.LeafTenR3.eliminates h M

theorem short (i : Fin 17) {s : Source} (h : s∈DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenSources.permitted i.val)
    (M : Mount s) : False := by
  fin_cases i
  · exact Certificates.Tariffs.LeafTenT0.eliminates h M
  · exact Certificates.Tariffs.LeafTenT1.eliminates h M
  · exact Certificates.Tariffs.LeafTenT2.eliminates h M
  · exact Certificates.Tariffs.LeafTenT3.eliminates h M
  · exact Certificates.Tariffs.LeafTenT4.eliminates h M
  · exact Certificates.Tariffs.LeafTenT5.eliminates h M
  · exact Certificates.Tariffs.LeafTenT6.eliminates h M
  · exact Certificates.Tariffs.LeafTenT7.eliminates h M
  · exact Certificates.Tariffs.LeafTenT8.eliminates h M
  · exact Certificates.Tariffs.LeafTenT9.eliminates h M
  · exact Certificates.Tariffs.LeafTenT10.eliminates h M
  · exact Certificates.Tariffs.LeafTenT11.eliminates h M
  · exact Certificates.Tariffs.LeafTenT12.eliminates h M
  · exact Certificates.Tariffs.LeafTenT13.eliminates h M
  · exact Certificates.Tariffs.LeafTenT14.eliminates h M
  · exact Certificates.Tariffs.LeafTenT15.eliminates h M
  · exact Certificates.Tariffs.LeafTenT16.eliminates h M

end DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenReceipts

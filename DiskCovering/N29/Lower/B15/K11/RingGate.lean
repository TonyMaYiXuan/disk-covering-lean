module

public import DiskCovering.N29.Lower.B15.K11.RingBlocks.Block000
public import DiskCovering.N29.Lower.B15.K11.RingBlocks.Block001
public import DiskCovering.N29.Lower.B15.K11.RingBlocks.Block002
public import DiskCovering.N29.Lower.B15.K11.RingBlocks.Block003
public import DiskCovering.N29.Lower.B15.K11.RingBlocks.Block004
public import DiskCovering.N29.Lower.B15.K11.RingBlocks.Block005
public import DiskCovering.N29.Lower.B15.K11.RingBlocks.Block006
public import DiskCovering.N29.Lower.B15.K11.RingBlocks.Block007
public import DiskCovering.N29.Lower.B15.K11.RingBlocks.Block008
public import DiskCovering.N29.Lower.B15.K11.RingBlocks.Block009
public import DiskCovering.N29.Lower.B15.K11.RingBlocks.Block010

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings

theorem all_prices (i : Id) : entryCheck i = true := by
  have bound := i.isLt
  by_cases before0 : i.val < 40
  · exact range_at RingBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Block000.checked i (by omega) (by omega)
  by_cases before1 : i.val < 80
  · exact range_at RingBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Block001.checked i (by omega) (by omega)
  by_cases before2 : i.val < 120
  · exact range_at RingBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Block002.checked i (by omega) (by omega)
  by_cases before3 : i.val < 160
  · exact range_at RingBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Block003.checked i (by omega) (by omega)
  by_cases before4 : i.val < 200
  · exact range_at RingBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Block004.checked i (by omega) (by omega)
  by_cases before5 : i.val < 240
  · exact range_at RingBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Block005.checked i (by omega) (by omega)
  by_cases before6 : i.val < 280
  · exact range_at RingBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Block006.checked i (by omega) (by omega)
  by_cases before7 : i.val < 320
  · exact range_at RingBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Block007.checked i (by omega) (by omega)
  by_cases before8 : i.val < 360
  · exact range_at RingBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Block008.checked i (by omega) (by omega)
  by_cases before9 : i.val < 400
  · exact range_at RingBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Block009.checked i (by omega) (by omega)
  exact range_at RingBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Block010.checked i (by omega) (by omega)

end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings

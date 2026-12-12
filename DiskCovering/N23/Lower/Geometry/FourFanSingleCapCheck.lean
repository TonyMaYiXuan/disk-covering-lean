module

public import DiskCovering.N23.Lower.Geometry.FourFanSingleCapData
meta import DiskCovering.N23.Lower.Geometry.FourFanSingleCapData

@[expose] public section

/-! Rational acceptance gates, independent of continuous single-cap proofs. -/
namespace DiskCovering.N23.Lower.Geometry.FourFanSingleCapCheck
open Root (gapCap upperRadiusQ)
open Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.FourFanSingleCapData

theorem tallPhase_checked : DiskCovering.N23.Lower.Geometry.TallFanPhaseCertificate.check tallPhase=true := by
  native_decide

theorem tip_checked : Energy.SupportCapacity.TangentCertificate.checkSinPi (390896963 / 2500000000) tipSin=true := by
  native_decide

theorem tip_comparison : (25/53 : ℚ)≤tipSin.lo := by
  norm_num [tipSin]

theorem sevenShort0D_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sevenShort0D=true := by
  native_decide

theorem sevenShort0E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sevenShort0E=true := by
  native_decide

theorem sevenShort1D_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sevenShort1D=true := by
  native_decide

theorem sevenShort1E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sevenShort1E=true := by
  native_decide

theorem sevenShort2E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sevenShort2E=true := by
  native_decide

theorem sevenShort3E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sevenShort3E=true := by
  native_decide

theorem sevenShort4E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sevenShort4E=true := by
  native_decide

theorem sevenShort_budget : ((18380633 / 100000000)+(15226803 / 100000000)+(6610543 / 50000000)+(3549231 / 20000000)+3*(3549231 / 20000000)+(-910428939111 / 5000000000000) : ℚ)<(997 / 1000) := by
  norm_num

theorem sevenLong0D_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sevenLong0D=true := by
  native_decide

theorem sevenLong0E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sevenLong0E=true := by
  native_decide

theorem sevenLong1D_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sevenLong1D=true := by
  native_decide

theorem sevenLong1F_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sevenLong1F=true := by
  native_decide

theorem sevenLong2F_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sevenLong2F=true := by
  native_decide

theorem sevenLong3E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sevenLong3E=true := by
  native_decide

theorem sevenLong4E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sevenLong4E=true := by
  native_decide

theorem sevenLong_budget : ((781161 / 5000000)+(10641201 / 100000000)+(9676861 / 100000000)+(15287853 / 100000000)+3*(15287853 / 100000000)+(5480202939 / 500000000000) : ℚ)<(123 / 125) := by
  norm_num

theorem sixCap0D_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixCap0D=true := by
  native_decide

theorem sixCap0F_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixCap0F=true := by
  native_decide

theorem sixCap0C_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixCap0C=true := by
  native_decide

theorem sixCap1D_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixCap1D=true := by
  native_decide

theorem sixCap1F_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixCap1F=true := by
  native_decide

theorem sixCap1C_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixCap1C=true := by
  native_decide

theorem sixCap2E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sixCap2E=true := by
  native_decide

theorem sixCap3E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sixCap3E=true := by
  native_decide

theorem sixCap4E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sixCap4E=true := by
  native_decide

theorem sixCap_budget : ((5065437 / 25000000)+(3831929 / 20000000)+(15245557 / 100000000)+(9846961 / 50000000)+3*(9846961 / 50000000)+(-212406155199 / 625000000000) : ℚ)<(249 / 250) := by
  norm_num

theorem sixOutside0D_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixOutside0D=true := by
  native_decide

theorem sixOutside0F_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixOutside0F=true := by
  native_decide

theorem sixOutside0C_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixOutside0C=true := by
  native_decide

theorem sixOutside1D_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixOutside1D=true := by
  native_decide

theorem sixOutside1E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sixOutside1E=true := by
  native_decide

theorem sixOutside2E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sixOutside2E=true := by
  native_decide

theorem sixOutside3F_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixOutside3F=true := by
  native_decide

theorem sixOutside3C_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixOutside3C=true := by
  native_decide

theorem sixOutside4E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sixOutside4E=true := by
  native_decide

theorem sixOutside_budget : ((977149 / 5000000)+(16546329 / 100000000)+(3035247 / 20000000)+(1898123 / 10000000)+3*(9668179 / 50000000)+(-768005406521 / 2500000000000) : ℚ)<(977 / 1000) := by
  norm_num

theorem sixTipShort0D_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixTipShort0D=true := by
  native_decide

theorem sixTipShort0E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sixTipShort0E=true := by
  native_decide

theorem sixTipShort1D_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixTipShort1D=true := by
  native_decide

theorem sixTipShort1F_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixTipShort1F=true := by
  native_decide

theorem sixTipShort1C_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixTipShort1C=true := by
  native_decide

theorem sixTipShort2F_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixTipShort2F=true := by
  native_decide

theorem sixTipShort2C_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixTipShort2C=true := by
  native_decide

theorem sixTipShort3E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sixTipShort3E=true := by
  native_decide

theorem sixTipShort4E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sixTipShort4E=true := by
  native_decide

theorem sixTipShort_budget : ((21789689 / 100000000)+(21292467 / 100000000)+(3342271 / 20000000)+(20240007 / 100000000)+3*(20240007 / 100000000)+(-2050775941447 / 5000000000000) : ℚ)<(499 / 500) := by
  norm_num

theorem sixTipLong0D_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixTipLong0D=true := by
  native_decide

theorem sixTipLong0E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sixTipLong0E=true := by
  native_decide

theorem sixTipLong1D_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixTipLong1D=true := by
  native_decide

theorem sixTipLong1C_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixTipLong1C=true := by
  native_decide

theorem sixTipLong2C_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixTipLong2C=true := by
  native_decide

theorem sixTipLong3E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sixTipLong3E=true := by
  native_decide

theorem sixTipLong4E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sixTipLong4E=true := by
  native_decide

theorem sixTipLong_budget : ((5254251 / 25000000)+(20354031 / 100000000)+(4105587 / 25000000)+(1961093 / 10000000)+3*(1961093 / 10000000)+(-1827013044371 / 5000000000000) : ℚ)<(499 / 500) := by
  norm_num

end DiskCovering.N23.Lower.Geometry.FourFanSingleCapCheck
